# Theorem 1 的量词与 N02 源码验收

本表记录 J6d 规格发布 `264cc9b4dc6171cd0332f5a6f3156660951dca20` 后的本地审查快照。取证时 `n02-author-02.json` 仍为 `WAITING_FOR_EXISTING_LOCKS`，排队起点 18:39:43 UTC，`native_started=false` 且已运行命令为零。表中的源码和独立查询均按实际字节重算；后续运行应按自己的输入与完成回执更新状态。

## 主入口的准确目标

固定论文第 22–23、3719–3720 行要求先选一个绝对自然数 \(n_0\)，随后对每个 \(n\ge n_0\)、每个闭光滑 \(n\) 维流形 \(M\)、其上每个给定的光滑正定度量 \(g\)，找同一个光滑嵌入 \(F:M\to\mathbb R^{n(n+1)/2}\) 实现 \(g\)。允许不定向、不连通的流形。固定宇宙 `u`，`Foundations/Target.lean` 的 `PrescribedMetricTarget` 和 `PrescribedMetricAt` 按此顺序定义命题，分别在同一 F 上要求光滑性、拓扑嵌入、每点微分单射和诱导度量等于 g。入口 `CriticalEmbedding.lean` 仅导入这一定义。其成功构建没有给出该命题的居民。

已读的 `Endpoint/UniformThreshold.lean` 用 `arithmeticOnTail C n` 将若干算术不等式统一至 `arithmeticThreshold C ≤ n`。`C` 在具体应用中须先于 M、g 固定，并证明真实几何代价受该 C 控制。原 `sameMap_conclusion` 消费同一 F 的光滑性、全局单射和等距恒等式。`physicalSeries_embedding_of_chart_residuals` 消费一条实际物理序列及增量恒等、分块导数预算、原度量的残差和高度界，才给其极限的嵌入结论。这些条件不会由一个切片推前界或有限个净载子导数估计自动产生。

## 已发布和已运行的 N01

`map_restrict_prod_Icc_le_of_abs_deriv_ge` 对实际可测标量映射，在每个竖直切片上以 \(|\partial_t f|\ge c>0\) 控制限制乘积测度的推前。N01 已发布于 `0c08d07afe618e7f0112f546e8eca9f77c6ccef5`。目标构建和独立查询均实际退出 0。`native-independent-01.log` 对 N01、其使用的 B07 加权推前引理以及私名加权消费者分别打印出 `propext`、`Classical.choice`、`Quot.sound` 三项。原物理比例映射、其真实纤维方向及统一导数下界仍是另需提供的实例数据。

## N02 的本地源与核验查询

以下七项均无该版本的原生成功输出。对 5865 字节旧生产者的首轮实编译已失败，目标退出 1；原生独立查询没有运行。下列 5752 字节是修订生产者。查询中出现的 `#print axioms` 行是待执行命令。

| 源文件或独立查询 | 字节 | Git blob | 逐字验收与查询覆盖 |
| --- | ---: | --- | --- |
| IntegerCarrierJets.lean | 5752 | `a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0` | 唯一公名的 899 字节头原文完整 |
| IntegerCarrierChecks.lean | 3018 | `3e14131f1d886362f9b943f45c2ddad725645539` | 移除两份匿名体后还原 1225 字节文件，含整函数乘积等式和单点 4H |
| IntegerCarrierTreeCheck.lean | 3781 | `d1aa4195cee7343d1c7bd7fc9788630438223f84` | 移除唯一匿名体后还原 992 字节文件，原出现预算、净支撑条件 |
| IntegerCarrierSegmentCheck.lean | 3169 | `f7652399472e924c84a3d0a1b29df3a43cdac85f` | 移除唯一匿名体后还原 957 字节文件，逐点环境 C² 与整段上界 |
| CarrierNativeVerification.lean | 4360 | `25d7fd168bb26ba4c682106099db20184f819cd9` | 两独立宇宙公名完整类型，原两匿名体逐字重演；请求公名及两个私名的公理 |
| CarrierTreeNativeVerification.lean | 4958 | `12882438b196de78aaef0ee5fafdc0344dfeba2f` | 三独立宇宙完整类型、原树消费者逐字重演；请求私名和公名的公理 |
| CarrierSegmentNativeVerification.lean | 4316 | `4b4aa6652e507e962f2478bdeaffc21fe4cab76f` | 两独立宇宙完整类型、原线段消费者逐字重演；请求私名和公名的公理 |

四个私名按顺序为 `integerCarrierProductReplay`、`integerCarrierFourReplay`、`treeCarrierOriginalBudgetReplay`、`normalizedCarrierSegmentReplay`。从重演部分恢复四份匿名声明，类型和每个实际证明体均逐字相同。前两份查询在续跑的 26 项输入内，线段查询另行运行。以上三份查询尚无可报告的 N02 传递公理清单。

三个完整类型没有要求 `FiniteDimensional`、`CompleteSpace`、标签或出现类型的 `Nonempty`、净支撑非空、标签映射单射。纯乘积等式对任意 E 成立；微分部分的 E 仅显式带实赋范空间结构，本身已有零向量。正性从 \(0<w\le w_l\) 只对 \(l\in m.\mathrm{support}\) 推出。在树消费者中，\(m=p.\mathrm{mapDomain}(label)\)，已抵消标签可以有零波长且无相位正则性要求。复指数产品使用 Lean 的全定义实数除法；物理载子的相位识别仍须使用同一次抽样及同一观察图。空净支撑、树叶标签重复与线段两端重合都包含在相应量词内。J6d 的 H 控制整段各段点的完整拉回相位 Hessian，包括坐标变换的二阶导数项。
