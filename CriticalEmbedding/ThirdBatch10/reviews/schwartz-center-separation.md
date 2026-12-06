# 等宽波包的中心距离与有限树

固定论文 3137–3148 的等宽波包估计已有可直接调用的 Lean 生产者。最近主控提交 e6d37a1c 的 `NewBatch08` 子树为 `1edd7b1793c7654c523ea031efc3a226161c64f3`，与已核对 48/48 份 Lean 源的子树相同。下表中 B08 名称均在 `CriticalEmbedding.NewBatch08`。

| 需要的量 | 已有 Lean 出口 |
| --- | --- |
| 真实局域包及高阶导数 | `centeredProfile d p f x = f (d⁻¹ • (x-p))`。`centeredProfile_weighted_jet_eq` 精确换算 dⁱ 倍第 i 阶导数范数，`centeredProfile_jet_le` 另保留任意 K 阶中心权。使用原 Correction 的 `weighted_physical_increment_jet` 及 Mathlib 的 `SchwartzMap.one_add_le_sup_seminorm_apply`。 |
| 真实两包相乘 | `separated_schwartz_inner_jet_le` 对 p、q、x 任取和任意自然数 K、L、k 给出 \(W_d(p,q)^L W_d(x,p)^K d^k\lVert D^k\langle f_p,g_q\rangle(x)\rVert\le 2^k P_{K+L,k}(f)P_{L,k}(g)\)。这里 W=\(1+\mathrm{dist}/d\)，P 为实际有限 Schwartz 半范数表。`separated_schwartz_metric_pair_jet_le` 和 `separated_schwartz_metric_cross_jet_le` 直接作用于两个真实位置 d·fₚ、d·g_q 的微分配对，输入升一级至 k+1；`separated_neutral_packet_jet_le` 处理已去掉双倍载波的中性部分。 |
| 沿树重分中心权及有限求和 | `packetWeight_graph_reserve` 接受任意有限顶点、边、两端标号与非负整数权，按边端出现次数把全部中心分离幂计入各顶点。无须另证换锚的标量三角不等式。`schwartz_metric_sums_jet_le_of_shell_counts` 再从两个实际族的半范数上界和壳计数控制它们的度量配对导数。 |
| 同一细锚上的慢因子 | `observationMultiplier_position_jet_le`、`observationMultiplier_velocity_jet_le` 接受 0<d≤ℓ、真实慢标量 a 的 ℓ-尺度导数表和真正细包 f，保留任意 W_d(x,p)^K。若 a 是宽度 ℓ 的平移实 Schwartz 包，直接用 `centeredProfile_jet_le` 供该表。分离权按宽尺度支付：\(W_\ell(p,q)\le W_d(x,p)W_\ell(x,q)\)，用细包 K+L、粗包 L 次幂即可兼保细锚定位。任意粗包不能统一支付 W_d(p,q)^L：取 x=p，p、q 相距一个固定粗宽，以非零高斯作包并令 d→0，零阶乘积保持正值。 |

T8-D `ThirdBatch08.exists_schwartz_gaussian` 交付等于标准实 Gaussian 的 Schwartz 函数。固定 globalEmbedding 的 `schwartz_lattice_jet_majorant` 给离散格上的可和导数控制；`exists_real_schwartz_resolvent` 求解固定的实移位 Laplace 方程。原 Correction 的 `finiteDiagonalCurlInverse_corrected_rows` 作用于给定次数的多项式行。把这些结果用于论文的**实际有限响应树**仍需原 #8 的物理两行 Schwartz 逆及输出半范数估计、点态混合返回的导数表，并逐节点证明响应恰是该算子作用于相同的强迫项，随后才可由线性提取固定中心因子。原蓝图 Q01.05h/Q01.06/Q03.01/Q04.02 已列这些接口。

本地 Issue 记录中 7416016798、7441814526、7452019269 已涉及对应的真实返回、波包预算及交接。现有 B08 定理完整覆盖本次希望补的等宽衰减；异宽乘积的上述接线也只用已有导数表与权重分配。本次不建议新领叶节点。
