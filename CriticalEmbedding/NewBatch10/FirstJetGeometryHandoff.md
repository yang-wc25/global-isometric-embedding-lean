# First-jet geometry handoff to original Reference owner

原 #2 Reference 负责 R02.b。L15 要在同一浸入的法丛上选一个零点均非退化的光滑截面，再用紧性得零点有限。L16 要相对端部区间扰动同伦，使其在整个乘积上横截，并在交点奇偶论证中允许扰动整个差映射。本次读取主线 `2d06e071983c8bce106f1a2df065f7a408610197` 及 Issue #1 的 541 条评论，至 `7450417845`。原认领和两项义务均归 Reference。[原 #2 认领](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415607827) · [L15、L16][A01] · [论文 95–125 行](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L125)

**验证状态。** 下列法丛、截面、标量喷流、固定标记的测度结论及 Mathlib 微分规则已有公开源码。T19 的候选 `span_firstJets_of_smul` 拟把标量的一阶数据联合张成与移动向量族的值张成合成乘积的一阶数据张成。T20 的候选 `hasFDerivAt_firstJet_sum_smul` 拟识别同一实际有限和的一阶数据对系数的导数，其匿名例加入固定背景并由联合张成推出满射。两组候选在本核读截点均未获原生 Lean 验证。下述专化和参数选取是给原主人的组装步骤。[T19 登记](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7449289335) · [T20 登记](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7450314156)

本说明只交接既有资源与待做的几何接入，不新增认领或公开 Lean 声明。原 #2 的 R02.b / L15–L16 所有权保持。T19、T20 各有两份完整未编译文本，均无正式源文件或原生 Lean / 类型 / 公理结果；B10 已完成发布声明仍为 98，最近联合原生核验范围仍为 96。**Theorem 1 remains OPEN。** 主协调随后于 `a9c53cc219e56cebbb87f84850ff4e60dc6b23f0` 重新核对相关源码；本次 T20 归档没有修改这里引用的既有源码。

## 在选取材料点以前固定两族

令 `A` 为欧氏空间 $\mathbb R^{2n}$，固定原浸入 $i:M\to A$、其光滑性 `hi` 和每点 `mfderiv` 单射 `hinj`。取 $V_z=\mathrm{normalSpace}(i,z)$ 及 `p := Phase1.immersionNormalPrebundle i hi hinj`。它给真实子空间纤维和模型 `K := KernelAtlasModel A (StrongDual ℝ E)`。总空间拓扑、`FiberBundle`、`VectorBundle` 和光滑向量丛结构均取自同一个 `p` 及 `immersionNormalPrebundle_isContMDiff`。此处欧氏模型上的内积用于切余向量的 Riesz 表示；论文的给定度量 $g$ 仍可独立选取。[原法丛构造，137–156 行][A03] · [Reference 目标假设][A02]

对 `V` 调用 `Stress.exists_finite_supported_spanning_sections`。输入为有限维实模型 $E,K$、紧 Hausdorff 光滑底流形、上述光滑向量丛，以及每个 $z$ 的邻域 $U(z)$。输出**同一组** $N$、中心 $b_j$ 和全局截面 $v_j$。每个 $z\mapsto(z,v_j(z))$ 光滑，$\overline{\{v_j\ne0\}}\subset U(b_j)\cap\operatorname{baseSet}(\operatorname{triv}_{b_j})$，每个 $z$ 都有 $\operatorname{span}\{v_j(z)\}=V_z$。结论的 `⊤` 属于真实纤维 $V_z$；局部生成截面允许在各自支撑外取零。与任一光滑标量相乘仍保留原支撑上界。调用者只提供局部丛图，无须全局切标架或法标架。[有限支撑截面的完整输入和三个结论，18–24、61–67 行][A04]

标量侧可直接用同一个 $i$。在有限参数空间 $P_s=\mathbb R\times(A\to_L\mathbb R)$ 先选定基 $(a_k,L_k)$，设 $\psi_k(z)=a_k+L_k(i(z))$。`existsAffineScalarJet` 在每个标记实现任意值与切余向量。进入一个开材料图后，`chartNamedScalarJets_apply` 给 $b=i\circ q$ 的实际读数 $(a+L(b\xi),L\circ Db_\xi)$；`surjective_fderiv_chartNamedScalarJets_fixed` 对这个读数在任意参数给出满射。取一个标量槽 `Unit`，由于上述读数对 $(a,L)$ 线性，通过 `Basis.sum_repr` 可将同一组基的像识别为联合张成族。基不依赖标记。已采用原有限标量图册的调用者可先用 `finiteFirstJet_hasFDerivAt`（129–134 行）识别真实参数导数，再由 `finiteFirstJet_vertical_surjective`（137–143 行，另需 `[I.Boundaryless]`）证明同一映射满射；取单槽和一次固定的参数基后才得到所需的标量联合张成。[标量喷流，26–33 行][A05] · [图内公式与满射，27–34、58–83 行][A06] · [原图册固定读数](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Incidence/JointJetFamily.lean#L123-L145)

## 真实局部读数与同一个参数

在 $z$ 选材料图 $\chi=\mathrm{extChartAt}\ I\ b$ 和丛图 $e$，要求 $z\in\chi.\mathrm{source}\cap e.\mathrm{baseSet}$。令 $q=\chi.\mathrm{symm}$、$\xi=\chi(z)$、$W=\chi.\mathrm{target}\cap q^{-1}(e.\mathrm{baseSet})$。`boundaryless_chart_target_open` 在实际无边界流形上给开 target；`contMDiffOn_extChartAt_symm` 只在 target 给逆图正则。结合逆图在 target 上连续，得到开邻域 $W\ni\xi$。`fixed_chart_derivative_injective` 在 $\xi\in\chi.\mathrm{target}$ 把 `hinj` 输送为 $D(i\circ q)_\xi$ 单射。以上上游两条关于开性和单射的声明用 `[IsManifold I 2 M] [BoundarylessManifold I M]`；给定的闭光滑欧氏模型满足它们。[开 target][B02] · [图内导数单射][B01] · [图逆光滑域，122–123 行][C04]

在 $W$ 读 $s_k(y)=\psi_k(qy)$、$t_j(y)=(e(qy,v_j(qy))).2$。`e.contMDiffOn_section_baseSet_iff` 把同一全局截面读为在 `e.baseSet` 光滑的模型值函数；`e.continuousLinearEquivAt_apply'` 在真实总空间点属于 `e.source` 时给纤维连续线性等价。因此 $t_j(\xi)$ 张成 $K$，且所有 $s_k,t_j$ 在 $\xi$ 有普通 Fréchet 导数。这就给出了 T19 拟消费的两个张成条件和两组可微性。导数须作用于实际移动函数 $s_k t_j$，包含 $s_k(\xi)Dt_j(\xi)$ 这一项。[截面坐标，545–571 行][C01] · [纤维等价，458–480 行][C02]

一次固定 $C=(I_s\times\mathrm{Fin}\ N\to\mathbb R)$。给实际光滑背景截面 $\sigma_0$，在 $M$ 定义 $\sigma_c=\sigma_0+\sum_{k,j}c_{kj}\psi_kv_j$。其局部坐标在 $W$ 等于
\[
G(c,y)=u_0(y)+\sum_{k,j} c_{kj}\,s_k(y)t_j(y),
\qquad u_0(y)=(e(qy,\sigma_0(qy))).2 .
\]
这是在同一个 $W$ 上对所有 $c,y$，逐纤维使用固定丛图 $e$ 的线性得到的等式。对每个 $c$ 和每个 $\xi\in W$，由 `Filter.EventuallyEq.fderiv_eq` 识别两个实际材料导数。因而真实一阶读数和展开式在整个 $C\times W$ 上相等，可以转移联合正则性。若仅在单一材料点假设每个参数各有一个相等的 germ，则不足以推出联合光滑；全域图逆和图外任意延拓无需光滑。T20 的拟议结论作用于 $g_{kj}=s_kt_j$。背景的一阶数据在材料中保留，在系数变量中为常数。[邻域相等与实际导数，258 行][C03] · [T20 合同](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/NewBatch10/FirstJetParameterPlan.md)

**联合光滑须另证。** 在开集 $S=C\times W$，用坐标投影、乘法、有限和及 `ContDiffOn.smul` 得到 $G$ 的联合 $C^\infty$。`ContDiffOn.fderiv_of_isOpen` 对 `IsOpen S` 和 $m+1\le n$ 产生总导数场的 $C^m$ 正则性，可取 $m=n=\infty$。对每个 $(c,y)\in S$，以固定 $c$ 合成 $y'\mapsto(c,y')$，得到真实材料导数 $D_yG(c,y)=DG_{(c,y)}\circ\mathrm{inr}$。由此联合一阶数据 $J(c,y)=(G(c,y),D_yG(c,y))$ 光滑。`contDiffOn_globalAtlasChartJets` 的公开证明已将这一步用于原标量图册，向量族仍需以上有限和与同域识别。[有限和与标量作用][C06] · [开集上总导数，907–908 行][C08] · [乘积分量][C07] · [固定参数切片，63–83 行][A07]

若测度接口要求 `Fin p → ℝ`，取 $p=\mathrm{finrank}_{\mathbb R}C$ 并一次选定 `(Module.finBasis ℝ C).equivFun.toContinuousLinearEquiv.symm`。对每个标记、图和坏层，预复合同一个坐标等价，链式法则即输送实际参数导数的满射性。`globalAtlasCoordinates` 和 `affineAtlasIncidenceProjectionNull` 的证明已有相应实践。单标记处任意目标可实现，并不推出同一个参数能在多个标记同时实现独立指定的目标；多个坏层共同避免要走下述零测选取。[一次固定参数坐标][A08] · [同一坐标的链式与满射][A09]

## 原主人待完成的两条链

- **L15。** 把原零值与秩亏的一阶数据写入每个实际 `NormalJetChart`，给开 host/window、方程、零点相关性、真实微分的核、竖直余维和可数覆盖。若材料维数 $d\ge r$、法秩为 $r$，零值及导数秩 $k<r$ 的光滑秩层在一阶数据中余维为 $r+(r-k)(d-k)$；实际坏图须证明此公式的所需下界。L15 取 $d=r=n$，最小坏余维为 $n+1$。`fixedMarkJetIncidenceProjectionNull` 对有限维实模型 $X,J,F$、实赋范模型 $B$，还要求同一 jet 函数在 `univ ×ˢ C.host` 联合光滑，且每个坏点的实际固定标记参数导数满射。得到各坏集投影零测后，`existsAvoidingCountableNull` 从一个共同正测度可行集选一次 $c$。还须将避开坏层转回同一 $\sigma_c$ 每个零点的竖直微分可逆，并由截面连续性得零集闭且紧，再以非退化零点的局部孤立性得有限性。[坏图全部字段与零测结论，17–48 行][A09] · [可数零集共同选取，28–31 行][A10] · [原 L15][A01]
- **L16。** 供组装的简化是在开时间区取 $\widetilde b(\tau,z)=(\tau,i(z))$，固定标量字典可取 $\{1,\tau,i\text{ 的环境坐标}\}$。坐标导数 $\mathrm{id}_{\mathbb R}\times D(i\circ q)$ 单射，故同一仿射标量论证也能读出时间方向。把 $v_j$ 拉回时间乘积，取给定平稳端区之外的光滑掩码 $\eta$。在 $\eta>0$ 处，乘掩码将一阶数据变为 $(\eta v,\eta D+d\eta\otimes v)$，这个线性变换可逆；在掩码恒零的端区沿用端点横截性，在缓冲带证明所需的小扰动控制。这些均是拟议的几何组装。此时 $d=n+1,r=n$，最小坏余维为 $d+1=n+2$，终产物是边界位于两端的紧一维零流形。若另走只用值张成的参数化 Sard 路线，投影源维 $p+1$、靶维 $p$，原等维 Jacobian 零测定理不足。交点奇偶分支依原方案扰动整个差映射。[原 L16 及相对条件][A01] · [既有标量图内公式][A06]

两种 L16 同伦须分别接入。论文 100–107 行比较固定 $i$ 的同一法丛截面，实际丛为 $\operatorname{pr}_M^*\nu\to I\times M$。122–124 行用于交点奇偶性的对象则是 $D(t,x,y)=i(x)-F_t(y)$，取值于固定环境 $\mathbb R^{2n}$。按原 Reference 允许的整差扰动路线，后者的材料域维数为 $2n+1$、目标秩为 $2n$，最小坏余维为 $2n+2$。不能由只扰动第二张图的参数满射直接支付这个完整材料域的全部一阶条件。若在该分支选全域辅助浸入，可用 $(t,x,y)\mapsto(t,i(x),i(y))$；其接入和相对边界仍由原主人完成。

每个秩层在矩形导数矩阵中独立选取 $k$ 行和 $k$ 列，得到可逆的 $k\times k$ 方形子矩阵，允许 $k=0$ 的空枢轴；零值条件与 Schur 方程必须一起计入余维。[独立行列的可逆子矩阵](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/RectangularMinorCover.lean#L30-L34)。固定一次参数坐标后，所有坏投影直接在同一个 `Fin p → ℝ` 的 `volume` 下表述，不需要声称任意连续线性等价保体积。零测排除和张成论证不要求底流形可定向或连通；有符号零点计数仍由 L14/L17 的相对定向局部系统承担。空流形取唯一空截面，逐点横截条件为空量词，不必选择一个材料点。

当工作区内 $\eta>0$，掩码一阶变换的点态逆为 $(w,B)\mapsto(w/\eta,B/\eta-(d\eta\otimes w)/\eta^2)$；这里 $(d\eta\otimes w)(h)=d\eta(h)w$。此逆不提供跨整个过渡区的统一界。若另外保护一片缓冲区，应通过紧性、横截性的 $C^1$ 开放性和固定有限族的统一 $C^1$ 控制选同一小参数球；这项证明与内部点态满射分开。

投影路线另有可用资产。`smooth_immersion_normal_projection` 证明同一 $i$ 的环境正交投影场光滑，固定环境基投影后在每点生成法空间；如还要求指定局部支撑和原法丛总空间光滑，前述 `exists_finite_supported_spanning_sections` 的结论已经包含两者。四列算子及带半径约束的球面喷流、`ν⊕1` 的两支稳定化截面，各有自己的纤维、支撑或切向条件。这里已获得原 $ν$ 的有支撑族，建议直接使用。[法投影][B03] · [四列变化][A12] · [球面喷流][A13] · [稳定化输入][A14]

## 固定源码索引与核读范围

定义/复用桥接角色已全文读取表内 25 个主要文件，按 UTF-8 重算 Git blob，合计 434,442 字节。A 为 `yang-wc25/global-isometric-embedding-lean@2d06e071983c8bce106f1a2df065f7a408610197`（14 件、124,388 字节，路径相对 `CriticalEmbedding/`）；B 为 `yang-wc25/global-embedding-lean@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`（3 件、5,733 字节，相对 `src/Foundations/GlobalEmbedding/Paper/`）；C 为 `leanprover-community/mathlib4@56a005855ea17e0b0958f73ec801ae140b0a1679`（8 件、304,321 字节，相对 `Mathlib/`）。另全文读取 A 的 `Reference/AUDIT.md` 和该目录全部 20 个正式 Lean 文件（含 5 个 Checks，历史日志除外），共 21 件、201,285 字节。该角色两批合计 **46 件、635,727 字节**。541 条 Issue 评论另计；本交接没有执行 Lean 命令或新增定理。

| ID | 路径 | Git blob | UTF-8 字节 |
|---|---|---|---:|
| A01 | [Reference/LEAF_OBLIGATIONS.md][A01] | `81ec75f9223a9a8e0a2ba98bc1b976f856e1cd5f` | 31827 |
| A02 | [Reference/BLUEPRINT.md][A02] | `d244a8a97ec6af2f06b51004843df94cb2a935b0` | 19631 |
| A03 | [Foundations/Phase1/NormalBundle.lean][A03] | `3808fc3964eb0c7e934359a421fdba27e5101b73` | 10040 |
| A04 | [Stress/BundleSupportedVariations.lean][A04] | `567e1c4a603ed944e47a091c55a3c175354405c1` | 4993 |
| A05 | [Coefficients/Continuation/ScalarJetSpray.lean][A05] | `bd16ad3b11d25052527231f225706e8398559684` | 4464 |
| A06 | [Coefficients/Continuation/ChartScalarJet.lean][A06] | `a918bbac51d8436a5059352ee906ac07abf89f90` | 5965 |
| A07 | [Coefficients/Continuation/GlobalJetAtlasCharts.lean][A07] | `bb42381ecbe35acfe0f79d866e5422993f7c1989` | 4565 |
| A08 | [Coefficients/Continuation/GlobalJetIncidence.lean][A08] | `e47e126c9501b423f1c539622de6f65139a522c0` | 5912 |
| A09 | [Coefficients/Continuation/ActualJetIncidence.lean][A09] | `fe94ab80bf8f830af30fa3a2c4e9920914b9fe5e` | 7395 |
| A10 | [Coefficients/Continuation/CommonElection.lean][A10] | `f7abb1e736bd2a037a94d7d34d7b351272c02352` | 5323 |
| A11 | [Coefficients/Continuation/AncillaryIncidenceNull.lean][A11] | `f14064543b49acddf286bbadcc618947b8d1e773` | 3616 |
| A12 | [Stress/ReferenceNormalVariations.lean][A12] | `35585f171e70c9bcfae88cf4fe19db901a9e2ac4` | 5409 |
| A13 | [Stress/ReferenceNormalSphereSpray.lean][A13] | `7f9eb5e968ed58912105f113c52d174cf4db91ad` | 9736 |
| A14 | [NewBatch10/StabilizedNormalSections.lean][A14] | `bc3a5cb3615437f66cb04cfe91f94ec98710b2ba` | 5512 |
| B01 | [FixedChartDerivativeInjective.lean][B01] | `a846fe5f64c2d49e593e20ef4e875db28282a5e8` | 2320 |
| B02 | [BoundarylessChartTargetOpen.lean][B02] | `9056fd07dc9437b8cffc8c813b5099cac2bff893` | 1483 |
| B03 | [SmoothImmersionNormalProjection.lean][B03] | `810ffaf26e495d5b8e9b61b5d02032272a409a42` | 1930 |
| C01 | [Geometry/Manifold/VectorBundle/Basic.lean][C01] | `d92d5ddd8741ccf5cf789d38c5c70db93b435092` | 34649 |
| C02 | [Topology/VectorBundle/Basic.lean][C02] | `1d7abae47792f25c6c5902929043d0e78a8d9b14` | 45356 |
| C03 | [Analysis/Calculus/FDeriv/Congr.lean][C03] | `c12096bdcf965e1e87796b566289cc6447cf8927` | 14891 |
| C04 | [Geometry/Manifold/ContMDiff/Atlas.lean][C04] | `a53e487ac5a111d4b27e8f5dd42d0cb21becb383` | 19213 |
| C05 | [Analysis/Calculus/ContDiff/Comp.lean][C05] | `e6c0c59e63096669d9f85c48ec8e52c43624d987` | 44691 |
| C06 | [Analysis/Calculus/ContDiff/Operations.lean][C06] | `c36d516222b580b03d899cddcf972f6447575dc9` | 48056 |
| C07 | [Analysis/Calculus/ContDiff/Basic.lean][C07] | `45aa7155c8026f4898151b11e63f2a6c368d2155` | 32769 |
| C08 | [Analysis/Calculus/ContDiff/Defs.lean][C08] | `c589e5644a4a5d3317e398c306ec04bea45041fd` | 64696 |

[A01]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md
[A02]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Reference/BLUEPRINT.md
[A03]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Foundations/Phase1/NormalBundle.lean
[A04]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Stress/BundleSupportedVariations.lean
[A05]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/ScalarJetSpray.lean
[A06]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/ChartScalarJet.lean
[A07]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasCharts.lean
[A08]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/GlobalJetIncidence.lean
[A09]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/ActualJetIncidence.lean
[A10]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/CommonElection.lean
[A11]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Coefficients/Continuation/AncillaryIncidenceNull.lean
[A12]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Stress/ReferenceNormalVariations.lean
[A13]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/Stress/ReferenceNormalSphereSpray.lean
[A14]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/2d06e071983c8bce106f1a2df065f7a408610197/CriticalEmbedding/NewBatch10/StabilizedNormalSections.lean
[B01]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/FixedChartDerivativeInjective.lean
[B02]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/BoundarylessChartTargetOpen.lean
[B03]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SmoothImmersionNormalProjection.lean
[C01]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean
[C02]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean
[C03]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Congr.lean
[C04]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Atlas.lean
[C05]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Comp.lean
[C06]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean
[C07]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Basic.lean
[C08]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Defs.lean
