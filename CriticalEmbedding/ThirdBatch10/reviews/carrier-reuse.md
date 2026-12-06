# 同一复载频及其实对数微分的查重

固定论文 2752–2756、2804–2807 和 3132–3136 明确给每一物理标签一个固定的实标量相位，包含实二次 chirp。由 d_l²=w_l，标签在本图的相位分子是 φ_l(y)=ξ_l(y−z_l)+Re H_l[y−z_l,y−z_l]/2；衰减的虚部留在包络中。对其他观察图，逐标签取这同一个函数的复合。在 2896–2908、2931–2937 中，保存净整数重数之后的最快波长用于读取同一复载频的微分。

| 核过的来源 | 符合的具体部分 |
| --- | --- |
| 固定 `globalEmbedding@3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 的 `IncrementsFastPhaseJet.lean:46`，`IncrementsOscillatoryMetricConjugation.lean` 与 `Initialization/Colored/FirstDerivative.lean:52` | 分别给单个复指数本身的高阶频率价格、实际诱导度量一阶复共轭公式及单个有截断相位的精确一阶导数。 |
| `ReferenceSignedPhaseJets.lean:99` 与 `ActualIncrementOriginalSignedPhaseJets.lean:77` | 分别给特定两张图中两个线性读数的四个符号分支、原生已给两相位的四个符号分支的导数界。没有有限净重数、各标签波长及真实复对数微分的联合输出。 |
| 主项目 `CriticalEmbedding.Phase1.phase_hessian_change_of_coordinates`，`Foundations/Phase1/ProjectionGeometry.lean:44`（blob `5f56cf24f8ada56eb8c2d46603af099b4c4d8a27`） | 任意实模型之间的复合 Hessian 在两个切向量上的恒等式，包含 dφ 乘 D²χ。`complexPhaseHessian_chart` 是其实微分实值的复相位特例。 |
| 固定 Mathlib 的 `Complex.exp_sum`、`Complex.exp_int_mul`、`HasFDerivAt.cexp`、`iteratedFDeriv_fun_sum_apply`、`iteratedFDeriv_const_smul_apply'`、`norm_iteratedFDeriv_fderiv` | 支持给任意有限净支撑做完整证明。`logDeriv` 的源只能是标量域，不能直接读任意材料域上的余切场。 |

在本地查到的固定依赖与项目源码里，没有发现同一现成声明把任意有限有符号多波长的实际复载频直接送到其无负波长损失的各阶实余切导数。659 条认领中，B03 的 7447222371 发的是整数标签和有限群中性投影的审查，B01 的 7451825949、7452019269 要求保留整张固定相位、chirp 与转移 Hessian。原 #8 蓝图 Q02.04 登记物理 `actual_mixed_gap`，第 124 行明确保留实际载频的链式法则及 guard 责任。后续已逐字检查 B03 的 `INTEGER_CARRIER_PHASE_AVERAGE_AUDIT.md`（8936B，Git `992c534500bd2c6bd1f9061c3692299e76dc2798`）和 `INTEGER_CARRIER_PHASE_HANDOFF_REVIEW.md`（3631B，Git `27e611a779e77c3c08b9370200de5f232506adcf`）。二者证明并复核 μ₅/μ₃ 提取中性项的数学计算，列出 +2 与 −1 标签碰撞的线性相位例子，并交接原 #8 的 Q04.01–03。二文均明确新增 Lean 声明为零，亦未给有限多波长的实际归一化余切导数界。

在上述归属内，最窄的独立可行证明以已净化的有限整数标签 m 及给定相位 φ_l 为输入。在同一开 U 上各 φ_l 有 k+1 阶连续真导数；常数 w>0 与各存活标签的 w_l≥w。定义 a 为这些同标签指数的整数幂乘积（等价于总和的纯虚指数）。从实际复余切场 K_c(x)=((w:ℂ)/(i·a(x)))·D a(x) 出发，证明 K_c 是实余切场 κ 的复标量嵌入，且 κ(x)=Σ_{l∈supp m}m_l(w/w_l)Dφ_l(x)。即使底层标签集中有未存活的极小波长，也无需比较其波长。空净支撑时 a=1，κ=0。

若 |m|₁≤4，真正的 κ 满足 ‖D^kκ(x)‖≤Σ |m_l|(w/w_l)‖D^{k+1}φ_l(x)‖≤4M，M 为同点原相位 k+1 阶界。可通过 U 上的恒等式、有限和/常数倍真导数与导数柯里化的等距性质取得。常数 4 与波长、标签总数、图的张数无关。每张图带真实不同 χ_l 时，以 φ_l∘χ_l 代入即可。要从各张图独立的输入价格推出 M，还须使用实际 Dχ_l、D²χ_l 等各阶界；直接假设恒定 Dχ_l 会漏去原稿第 2901 行的项。物理标签映射、抽样、实际符号、行列式下界及混合逆仍需其 owner 实例化。
