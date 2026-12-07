# H31 普通双点的左应力与左右两核

本次对固定 globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 的源码归档逐一读过 3784 份 `.lean`、共 27919782 字节。以真实 `rankQBlock*`、`rankQSchur` 和对偶、伴随、消去等用语交叉检索，并核读命中与相邻定义。该范围内没有找到对下述左图的现成完整 CLM 声明。`Round2/GaugeOrbit` 给的是方程微分消去目标 GL 轨道切向。此检索不含本仓其他窗口的私稿。本仓规范 `SignedPencils/dependencies.json` 在 `8bced40fb23f66c52b12c86059a5c4381557189d` 的 blob 为 `4fe9af42391069b75c6df61ec550a899a68921a5`，P04.03.b 将同一选定左右二面的指定秩块、实际角运动与物理下界列为尚在发展的输入。以下供该 owner 接线，本次未新增公共声明或运行 Lean。

## 左泛函及真实应力

在固定高点算子 B 和同一目标空间 K 上，用 B.range 及其正交补的投影 p、q 表示真实 C 的四块 A,N,M,D。`src/Upgrade/Upgrade/RankQSchur.lean` 43–61（`e391ae109b2133f9e20354cb6991393d1b5a10a9`）定义这四个 CLM 与 S=D−MA⁻¹N。A 可逆时，写 T=q−MA⁻¹p。由 `RankQSchurRank.lean` 20–32（`6cee563f4d399342aa682e4e505f1b51308f3f4e`）的参考分裂 x=section(Bx)+k，得 T(Cx)=Sk。因此 v∘S=0 给出 ℓ=v∘T 且 ℓ∘C=0。T 在 B.rangeᗮ 上是恒等，故可由限制恢复 v，独立的左行传输后仍独立。反向将 ℓ∘C=0 先作用在 section(r)，求出 ℓ 在 B.range 上等于 −vMA⁻¹，再作用于 k 得 v∘S=0。

ℓ 属于 StrongDual ℝ K。实际应力 Q=(InnerProductSpace.toDual ℝ K).symm ℓ，满足 ⟪Q,y⟫=ℓ(y)。固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，`Analysis/InnerProductSpace/Dual.lean` 136、178（`cd302fa7a3761508b300b74c960e386a852019cb`）给精确 Riesz 接口。在固定 K 上，光滑的 C、v 及 A 的可逆性由 `RankQSchur.lean` 101–106 所用的 `contDiffAt_map_inverse`、`clm_comp`、减法给出 ℓ 光滑，再复合固定实线性 Riesz 逆即得 Q 光滑。若 K 或实际内积变化，应给出同一材料图内的识别。

## 三个独立左行给出全域光滑目标

在实际余核 T₀=(B.range)ᗮ 上，已将 a,c₀,c₁ 识别为三个独立的实际线性泛函时，三行求值 T₀→ℝ³ 满射。取一组固定连续线性右逆并限制到前两坐标，得到 j:ℝ²→T₀。于是对 Cₛ=(a,c₀+s c₁) 有 Cₛj=id，对所有实 s 同时成立。Pₛ=id−jCₛ 的像为 ker Cₛ，核为固定 H=range j。`Topology/Algebra/Module/Complement.lean`（`f8b9305f1ce1613b4fec4c97ca03ac903c6e7959`）139 给 H 与 ker Cₛ 的拓扑补性，249、264、286 给投影像、核与余投影，477、487、497 给同一商 T₀/H 到 ker Cₛ 的连续线性等价及其公式。这两个商等价的复合就是 Pₛ 在 ker C₀ 上的限制，逆为 P₀ 在 ker Cₛ 上的限制。用固定 T₀ 里的仿射公式处理参数光滑性，避免依赖变空间的光滑结构。

设真实参考方块的缺陷维数为 r，右二面 R 位于高点真核，取核为 R 的满射补投影 π:ker B→E′，以及等维识别 J:E′≃L ker C₀。令 Zₛ=Pₛ∘incl∘J∘π，实际右核就是 R，像就是 ker Cₛ，左消去子就是 Cₛ 的两行所张空间。故秩为 r−2。Z(ε,s)=ε Zₛ 全域光滑，Z(0,s)=0。固定 ε≠0 保两核；ε=0 时零块的核增大。三行独立本身已蕴含 r≥3。P04 `exists_smooth_schur_family_lift`（`SchurFamilyLift.lean` 16–23，`c97da427b6498c0c133daf85acb68171c6abf949`）在实际 Schur 映射同一高点有零值、解析且实际导数满射时，可直接吃此全域族，给每个中心线点附近的实际提升与芽等式。

若仅有 C₀j=id 而无上述三行共同右逆，则 id−j(Cₛj)⁻¹Cₛ 仍可用于 Cₛj 可逆的邻域；这条局部合同须配 B01 局部坐标或先将目标光滑延拓。对上述三行构造无需另行延拓。实际选择的高点右二面、左行在真实余核上的识别、原标签的物理读数以及固定正开口的谱和概率下界，仍由几何 owner 提供。
