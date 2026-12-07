# PROPOSED / NO_BODY — 单参数、材料维数比靶多一的坏零点投影

声明全文见 `private-declaration.proposed.txt`。本票只评估条件和依赖。尚未认领、编写证明或运行 Lean。参数模型是同一个 P = Fin 1 → ℝ 和它的 volume；材料空间 X、方程靶 F 分居独立宇宙，沿用 T26 的六个实例。S 是任意联合开域。联合 C∞ 属于同一 f；只在属于 S 的坏零要求总导数满射。结论为几乎每个**同一 a** 对其切片中**一切 x**成立。

| 接点 | 输入及可复用证据 |
| --- | --- |
| 坏零点附近的二维图 | 令 R 为 S 中零且材料切片导数非满射的点。在 z₀∈R 使用 `GlobalEmbedding.Paper.regular_level_local_graph`（固定 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b，`src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean:27–37`，7098B/Git47549bd8825463e0667aebfefadf76709de97932）。有 K=ker Df(z₀)，dim K+dim F=dim(P×X)，故 dim K=2。图 g:K→P×X 在 W 开域光滑，g '' W=V∩f⁻¹'{0}，V 为坏中心的开邻域。保留 K 作源；P 维一，不能像等维 T26 那样选择 P≃L K。 |
| 移动坏点的消参 | 取 q=fst∘g，B=W∩g⁻¹'R。对每个 u∈B，z=g(u) 仍属 R，此处再次使用 hsur。W 开且 f∘g 在 W 恒零给 L.comp T=0，其中 L=Df(z), T=Dg(u)。材料切片导数是 L.comp inr，总参数投影导数是 fst.comp T。ER4 的原私有证明给 Dq(u) 非满射。等维 T26 已验收证明行 70–102 是这些点态操作的参考；其既有公头要求材料与方程靶等维。 |
| 一维靶与二维端点 | 固定 mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679，`Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean:610–613` 的 `surjective_of_nonzero_of_finrank_eq_one` 直接应用于 Dq(u).toLinearMap。由 `Module.finrank_fin_fun ℝ` 给 dim P=1，逆否即此线性映射为零；`ContinuousLinearMap.coe_injective`、`toLinearMap_zero`（ContinuousLinearMap/Basic:118,338）给原 CLM 为零。q 在 W 上光滑，所以 B 每点均有环境 C²。同文件可用 `plane_scalar_critical_endpoint` 取源 K、靶 P、子集 B 和同一 q，得到 volume (q '' B)=0。 |
| 从局部图回原参数 | 由 R⊆f⁻¹'{0} 及图像等式，q '' B=fst '' (R∩V)；反向包含只需为每个坏点取图像见证。g(0)=z₀ 和 g 单射都不需要。`GlobalEmbedding.Paper.avoidance_image_null_of_locally_null`（AvoidanceCountableLocalNull.lean:21）在有限维实模型 P×X 上给出 volume (fst '' R)=0，再将其补集读作声明的 AE 量词。R、B 及它们的像均无需可测。 |

**源闭包。** 原 RegularLevelLocalGraph 源只有四个直接 Mathlib 导入：Implicit、ContDiff.Operations、ContDiff.RCLike、FiniteDimensional.Lemmas。四者本就是 combined02 的直接导入第 3、4、5、7 行；与既有 combined02 及 ER4 源闭包取并之后，该图生产者只增加前述一个固定 GlobalEmbedding 模块。此为源级比较，未核任何新编译工件。

**实际拼装边界。** 将来若得到归属与实施许可，应在一个文件内保留原 combined02 的七个私有证明及参照源 17136B/Git6a7c79a540c7e3468ebcfbdf02f818d9deea3288，和 ER4 的单个私有证明及参照源 1109B/Gitd71c8cca980b3f7f5c0914ec5380cb90a9578152，按合法文件头合并 imports、保留各自名称空间和声明/正文；应另核可逆组合及完整依赖。两个私有源均无 native 结论。提案没有将标量端点、局部零测或超额一的 Sard 结论列为调用者前提。

若 F 零维，切片到 F 的线性映射一律满射，R 为空；X 维一可由 hdim 直接容纳。S 亦允许为空。若仅假设总 f 联合 C²，则所选现有图定理的 C∞ 假设尚无来源；这是另一合同。本提案仅处理 p=1 的欧氏参数投影；更高维参数的正秩切片、一般 Sard、原 Reference 的几何家族和相对端区仍留原归属。完整认领排重由定义角色另核。
