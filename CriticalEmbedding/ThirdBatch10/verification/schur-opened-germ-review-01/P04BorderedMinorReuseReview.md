# P04.02 坏集的加边子式与有限枢轴图

沿用原 P04.01.d、P04.02.b–c 的归属。固定 r=96。`exists_lowRank_alternating_combination` 给出的三系数向量非零，所得交替型允许为零。`SignedPencilsScratch.election_cost`、`symmetric_bad_codim`、`alternating_bad_codim` 已给 n≥12000 的本项整数界及两项费用；这里仅说明如何将这些数用于已有避让定理。本文是源码和数学接线审查，未运行 Lean。

**枢轴覆盖。** 对秩 k≤8 的实对称矩阵，令 K 为其双线性型的根空间。k 个标准基向量可选得在商空间模 K 的像成基，故它们张成与 K 互补的坐标子空间 W。`exists_linearIndependent'`（下表 LI:801–804）从指定坐标像中选线性无关生成族；`ker_restrict_eq_of_codisjoint`（Orth:196–198）把受限型的核化到 K 在 W 中的原像。对称性确保 K 为左右公共根，所以限制非退化。Bilin:491–499 将其转成坐标主子矩阵 A 的 det A≠0。这些是从已有接口组合所得的主块结论。交替型秩≤2 时，非零项 aᵢⱼ 的二阶主块行列式为 aᵢⱼ²>0，因而非零低秩型恰有秩二。秩零用空主块，约定 det A=1。固定秩、坐标子集 I 及其次序即可；有限个 I 覆盖全部这些秩层。

**光滑方程。** 固定 I。对补集指标 u,v，以 (I,u) 为行、(I,v) 为列，取该 (k+1) 阶加边子式 Eᵤᵥ。每个 E 是原始矩阵条目的全域多项式。相关点 rank M=k，故 Eᵤᵥ=0：否则该子矩阵秩为 k+1，与 Rank:236、301 的秩界矛盾。在 det A≠0 处，Schur:369–373 给 Eᵤᵥ=det(A)·Sᵤᵥ，其中 S=D−CA⁻¹B。因此相关零点处 dEᵤᵥ=det(A)·dSᵤᵥ。避让只用 R 包含于零集，无需为此再证明整矩阵的秩可加公式。若使用既有核/值域分裂，GE `rankQSchur_finrank_range` 与 `rankQSchur_eq_zero_iff_rank` 已给这两条等式，见 SchurRank:125–138。

对称 M 的 Eᵤᵥ=Eᵥᵤ。交替 M 的 Eᵥᵤ=(−1)^(k+1) Eᵤᵥ，在 k=0,2 时取负，故对角为零。取含对角或严格上三角的独立方程即可。固定其余块变化 D 时，dE 为 det(A) 乘这些自由条目的恒等映射。每个交替失败组选一个系数不为零，齐次归一为 cⱼ=1，共三个图；另外两坐标属于标记。即使三个系数的合成矩阵为零，仍用空枢轴保留对应关联点。s 个对称失败组、g 个交替失败组有至少 3916s+4371g 个待检独立方程，标记维数只增加 2g 一次，净费用至少 3916s+4369g。

**尚需物理数据。** Avoid:48–67 要求 D 在开参数集 P×整个标记流形 Y 上联合 ContMDiffOn ∞，对每个相关零点其实际 mfderiv 的秩严格大于 dim Y。子式消除了枢轴分母，不会把仅局部定义的物理行表光滑延拓。若真实数据只在联合开图给出，先取可数个乘积开片 P′×U，再以 U 作开子流形，或供给真实延拓；有限坐标枢轴与系数图不增加可数性负担。必须由同一次实际系数变分同时控制所用各组的余方程；只知每一组分别满秩不足。对称与交替矩阵空间中的自由 D 变化只证明目标侧导数满射。最后在同一非空参数开集处理所有失败型并保留第一轮约束。避让不要求投影像本身光滑。

**固定原件。** 下列身份按“字节数 / Git blob / SHA-256”实读。Mathlib 固定 `56a005855ea17e0b0958f73ec801ae140b0a1679`，路径前缀 `Mathlib/LinearAlgebra/`。GE 固定 `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`。

- LI `LinearIndependent/Lemmas.lean` 45066 / 79cd963f2d18ce62bfd89645d9d142209a20e529 / af22830e5b10d7eb4775f6c75bff6f9ca8505e786cf6070117fbb7a25af40a6b
- Orth `BilinearForm/Orthogonal.lean` 14493 / 800c3d3786dddfd44e7b84ad4bb0fab32cc35ebe / 7235a12611e5e1f729bd3c73c8b5aafbe1584af9e0958082f85ed3591bdb46e6
- Bilin `Matrix/BilinearForm.lean` 21153 / 0e8466851174f439a2a42dfb647315c8ac6fc313 / 2f627148fda0c3a8f2435e9855cbcb15ab71ee6daf270cd4d53b0719dc00379c
- Rank `Matrix/Rank.lean` 31712 / a8e14c43f0691063d81c08cb1fae57f663518077 / 0df19925c641b9d3bbec179130c5af54be7efa28955a668447e0cb51d451a284
- Schur `Matrix/SchurComplement.lean` 22417 / 5016995802ec5832ee859457844f3ec8fe0671e3 / 1f55725376cc3aabb225fa82a3b307bdbbe56bf0d56435c8716da6336c1a42eb
- SchurRank `src/Upgrade/Upgrade/RankQSchurRank.lean` 6997 / 6cee563f4d399342aa682e4e505f1b51308f3f4e / 91cbbaf38e596082564a1db760216c5643d4c1e98eeac21ecf3ae9c8a6648778
- Avoid `src/Foundations/GlobalEmbedding/Targets/FiniteParameterAvoidance.lean` 11187 / 929963b55900a4d21d2c19c3e50d5eeaa1eac007 / b5e8a1c3c4b336b4cae82f3aac23efd4922e717773eb6caecd11100b881ff2d3
