# Reference L15–L16 的法截面一阶数据

论文用有限个紧支局部标架扰动同一浸入的法截面。L15 需要零点处的竖直导数可逆。L16 保持端点并使同伦横截于零；交点奇偶性还要对整个差映射作相对扰动。原 Reference 认领 7415607827 保有这些构造。以下给出已有接口和未编译候选之间的接线。这条充分路线优先使用 Stress 的同一有限真实法丛截面族；原 L15 的零截面横截条件只要求在零点控制竖直导数，无须先张成全部环境一阶数据。[论文 100–107、122–124 行](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L100) · [原认领](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415607827)

## 用原图册读取同一组受支撑截面

1. 固定光滑浸入 `i : M → A`，其中 A 是有限维欧氏空间。令 `p := Phase1.immersionNormalPrebundle i hi hinj`，`hinj` 是同一映射在每点的实际 `mfderiv` 单射。纤维是 `normalSpace i y`，模型是 `KernelAtlasModel A (StrongDual ℝ E)`。在原有限维实内积基础模型上，安装这个 `p` 的总空间拓扑、纤维丛和向量丛实例，用 `immersionNormalPrebundle_isContMDiff` 安装光滑丛结构。
2. 在紧 Hausdorff 基底、有限维基础模型和纤维模型上，`Stress.exists_finite_supported_spanning_sections` 以实际光滑丛及每点邻域 `U x ∈ 𝓝 x` 为输入，一次给出中心 `a : Fin N → M` 和全局截面 `b : Fin N → (y : M) → ν y`。每个总截面光滑，非零支撑的闭包包含于相应的 `U (a j)` 与平凡化基域的交；在每个 y，这些列的值张成真实纤维 ν_y。
3. 取共同材料开集 W，使材料图 ψ 的逆及原法丛平凡化 e 都有效。局部列由同一个全局截面族给出，`y = ψ⁻¹(z)`，`t_j(z) = e_y(b_j(y))`。线性纤维等价把值张成送到固定模型；总截面光滑给出这些读数在 W 内的可微性。另需一组固定标量列，其值和材料导数在标记处**联合张成**。已有 `surjective_fderiv_globalAtlasChartJets` 对特定有限标量图册给出同一全局参数在合格图内的满射，保留 `[I.Boundaryless]` 和源域条件。该定理的目标是 `N → 标量一阶数据`，只要求 `Fintype N`，空 N 的满射不能提供标量列。此处固定 `N := Fin 1`，取第 0 个分量，再一次选定该参数空间的基，识别各基列及其实际材料导数，分离给定背景。[标量图秩定理](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d769577b2b53cfdacf1d600d1223a4de02b23c35/CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasChartRank.lean#L17)
4. T19 候选 `span_firstJets_of_smul` 取标量联合张成、有限向量列的值张成及各列可微性，输出同一乘积族 `s ℓ • t j` 的实际一阶数据张成。T20 候选 `hasFDerivAt_firstJet_sum_smul` 给出同一有限系数数组 c 对值和材料导数的参数导数。要识别这条实际族，需对所有 c 在同一 W 上建立截面读数等式，再加回背景；c 的坐标不能随材料点重选。T23 候选处理纤维坐标变化，T24 候选处理源坐标变化。四者均为未编译文本，当前还不能作为已验收模块导入。

## 固定一个法平面的投影读法

在标记 x 取 `K = ν_x`，令 `P_y = ν_y.starProjection`、`π_K = K.orthogonalProjectionOnto`。对固定环境基 `u_j`，到 K 的坐标读数为 `t_j(z) = π_K (P_(ψ⁻¹ z) u_j)`。内层输出本在随点变化的 ν_y；外层 π_K 给整族固定余域。在标记有 `t_j(ψ(x)) = π_K u_j`，由 π_K 满射得到值张成 K。`fixed_chart_smooth_normal_projection` 在中心图的实际开目标上给出光滑性，`smooth_immersion_normal_projection` 给出原场光滑性；二者均要求有限维实模型、光滑流形、`BoundarylessManifold I M` 及同一 `i, hi, hinj`。

在标记处 `π_K ∘ subtypeL_νₓ` 是恒等。若在固定中心的整个窗口内用 K 值读数检测截面是否为零，需对每个 y 证明该纤维读数是单射。已有 `planeProjection S T = T.orthogonalProjectionOnto.comp S.subtypeL`；`nearby_planeProjection_bijective` 在两实际环境投影之差的算子范数小于 1 时给双射。连续性允许在中心缩小窗口。仅需有限个全局法截面的逐点值张成时，`y ↦ P_y u_j` 已经足够；在紧 M 上其闭支撑也是紧的。若要求原来的局部支撑或相对端区条件，须另安排有限图覆盖、光滑截断、覆盖各标记的平台区和固定端区，并统一保留全部列号。整个图的差界、支撑包含于某一指定图及图逆的全域光滑性仍须各自核对。

## 投影求导所需的已有代数

在上述实际开材料图内固定 `z₀ = ψ(x)`，令 `Pfield(z) = P_(ψ⁻¹ z)`。固定图中的光滑性给出 `DifferentiableAt ℝ Pfield z₀`，因此 `1−Pfield` 也在 z₀ 可微。记 `P = Pfield z₀`，`L(h) = fderiv ℝ Pfield z₀ h`。若原截面读数在 z₀ 可微，且其实际一阶数据为 `(v,D)`，投影后为 `(P v, P ∘ D + (h ↦ L(h)v))`。由同一图内各点的投影恒等式，`z ↦ (Pfield z).comp (Pfield z)` 与 `Pfield` 在 z₀ 的邻域滤子上相等。固定依赖中的 `fderiv_normal_tangent_constraint` 取外场 `1−Pfield`、内场 `Pfield`，由这个芽等式得到 `L(h) ∘ P = (1−P) ∘ L(h)`。于是上述一阶算子幂等。Mathlib 的 `IsIdempotentElem.mem_range_iff`、`range_eq_ker` 把像表示为固定点集，得到条件 `P v = v` 和 `(1−P) ∘ D = (h ↦ L(h)v)`；`Submodule.span_image` 输送生成集。单点幂等本身不能求导，非零列的 `L(h)v` 项应保留。`Phase1.fderiv_projection_apply_of_local_splitting` 另要求算子场 P、B 在标记处可微，`B ∘ P = 0`、`P ∘ P = P` 在该点的芽上成立，`Id−Pₓ = R ∘ Bₓ` 在该点成立，且 `Q ∈ ker Bₓ`。这些条件给出 `DPₓ(h)Q = −R(DBₓ(h)Q)`。T18 的 `range_fderiv_clm_apply_eq_comap` 刻画固定输入向量处单个评价微分的值域。此处无需再建投影喷射包装定理。

真正的共同图域或芽等式、联合光滑参数族、统一小参数、时间截断和端部固定区仍须由原 Reference 组组装。对有边界的材料域，应先说明何时可用普通导数。L16 的截面零集可为有边界的一维流形，交点计数的整个差映射另有其实际环境目标；共同 Sard 参数及多标记条件均未由上述点态接口证明。

## 固定来源与证据

项目源取 [d769577b](https://github.com/yang-wc25/global-isometric-embedding-lean/tree/d769577b2b53cfdacf1d600d1223a4de02b23c35/CriticalEmbedding)，依赖取 [3f5c2a6b](https://github.com/yang-wc25/global-embedding-lean/tree/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src)，Mathlib 取 [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib)。

| 固定文件及声明行 | Git blob |
|---|---|
| 项目 `Foundations/Phase1/NormalBundle.lean` 137、148；`Stress/BundleSupportedVariations.lean` 61 | `3808fc3964eb0c7e934359a421fdba27e5101b73`；`567e1c4a603ed944e47a091c55a3c175354405c1` |
| 项目 `Stress/ReferenceNormalVariations.lean` 28、50、69，固定点四列环境算子的值张成、光滑性 | `35585f171e70c9bcfae88cf4fe19db901a9e2ac4` |
| 项目 `Reference/NearbyPlanePolar.lean` 17、48；`Foundations/Phase1/ProjectionDerivative.lean` 30 | `25ad840a1ca478945eac4520afcdf3013a4d8a87`；`6fe2daf97f5e5dcd6e0c4b00b23a9fbeff2a3a1f` |
| 依赖 `Foundations/GlobalEmbedding/Paper/{FixedChartSmoothNormalProjection,SmoothImmersionNormalProjection}.lean` 23、16；`Upgrade/Round2/GaugeProduct.lean` 32 | `fa024241bf9f87b1e977b222ed8ab9f7d25e7b34`；`810ffaf26e495d5b8e9b61b5d02032272a409a42`；`567216f4e30beb6db13329e18d0c7a59ab14e106` |
| Mathlib `LinearAlgebra/Projection.lean` 658、699 | `ee8e2da094ad7b150881c52490138a35da4226f2` |

两份 Stress 源的旧 `strict06` JSON 分别为 `8ab2074ece5e6307eaadaf91bd8a2ce8023868a2`、`f2d83c394ed710b1d1bc1dfe9e71af072453c20e`。两次均为同源实际 exit 0，配套日志 `56f4a983f90689004ac8aa8d5d1283f2689bb840`、`4066c1c5aca0730b0751309de7043242e752de0e` 列出对应声明的 `propext, Classical.choice, Quot.sound`。本轮重读源码与历史回执，没有运行 Lean。上述 13 个选定源及回执共 81,283 字节。论文、上文引用且已在 T24 来源中全文核对的 `Coefficients/Continuation/GlobalJetAtlasChartRank.lean`（3422B，Git `d8adac9c930d4b454de7bf6cfa04674153351ff9`）、已读的 `LinearAlgebra/Span/Basic.lean` 254、T18 以及四个未编候选另计；13 项不是完整导入闭包。Theorem 1 仍开放。
