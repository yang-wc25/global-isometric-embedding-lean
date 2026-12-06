# 有限净标签载子的实际微分与高阶界（阶段一候选）

本记录仅作认领前审查。当前规范证明仍只有 N01。本候选的一条无体 Lean 头见同目录 carrier-interface.lean.txt。固定论文为 60a95780c6dbbfca98a43b67b6837965cf17ff1d 的 TeX 第 2801–2812、2832–2844、2853–2867、2896–2909、2929–2966、3132–3154 行。

## 已有出口与边界

固定 Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 有以下相应构件。

* Analysis/SpecialFunctions/ExpDeriv.lean 的 HasFDerivAt.cexp 允许实基域、复值函数，其结论保留同一个复指数及真 Fréchet 导数。
* Analysis/Complex/Basic.lean 的 Complex.ofRealCLM 给出实数嵌入的连续线性映射；同一文件的 Complex.ofRealLI 是等距的实线性嵌入。
* Analysis/Calculus/ContDiff/Defs.lean 的 ContDiffAt.eventually 对有限阶给出同阶的邻域性质。Analysis/Calculus/ContDiff/Operations.lean 中的 iteratedFDeriv_sum_apply、iteratedFDeriv_const_smul_apply' 给出有限和及常数数乘的真高阶导数，norm_iteratedFDeriv_fderiv 把真导数场的 k 阶范数换成原函数的 k+1 阶范数。
* LinearIsometry.norm_iteratedFDeriv_comp_left 保持实数嵌入下的高阶导数范数。Complex.exp_sum、Complex.exp_int_mul 对应实际指数乘积与有符号整数幂。
* 上游 globalEmbedding 的 actual_complex_demodulated_residual_real 已处理一个给定相位处的实部恒等式；actual_inverse_slow_weighted_jets 及其 sample 版已处理正阶矩阵表归一化后的逆导数。这里都不重造。

原 #8 Q03 仍负责造出各实际站点、祖先、同一相位的 chart pullback、真实 symbol 的行列式守卫及完整 mixed inverse。B03 的有限根平均负责相关净标签代数。上述事实和本候选只作复用，最终认领前尚待主控读取最新登记作排重。尚未核定一个现成定理已直接给出此候选的整个结论。

## 量词

给定任意实赋范模型空间 E、一点 x、有限有符号净标签 m 和观察阶 k∈ℕ。每个存活 l 的完整物理相位 φ_l 在 x 有 k+1 阶连续导数。对于最快**存活**波长 w，只要求 w>0 且 w≤w_l 于 support m。已抵消标签既不计入最快波长，也不需要 w_l 正或 φ_l 光滑。空支集、k=0、零维源空间均允许。κ 的定义是真实复值载子的复系数对其实 Fréchet 导数的数乘。

设 Φ=Σ m_l φ_l/w_l，a=exp(iΦ)。所求 κ(x) 是 Complex.ofRealCLM 与真实协向量和 Σ m_l(w/w_l)Dφ_l(x) 的复合，直接提供各标签的真实 CLM 系数。上界按每个原相位的真 (k+1) 阶范数求和，权重为 |m_l|w/w_l。这里没有输入 κ 已实值、κ 的导数表、已归一化的矩阵导数、bad-event 率或 inverse-jet 假设。

## 细依赖与证明方案

1. 证明内部取 S=Σ m_l(w/w_l)φ_l。在所有存活 l 上，有限阶 ContDiffAt 经有限交得到 x 的公共邻域，可在那里计算一次导数。在这个邻域按实基域作复指数链式法则，使用 exp 的无零性以及 (-i)i=1，得到 κ 与 D(ofReal ∘ S) 的局部相等。直接在单点乘除后再求高阶导不能推出该步。这里始终只用有限 k+1；不把点式 C∞ 当作共同的光滑邻域。
2. 在 x 由 ofReal 的真实线性链式法则及有限和的一阶导数计算，给出头中的系数和 CLM 恒等式。特别对每个 v，其值是 Σ m_l(w/w_l)Dφ_l(x)v 的复数嵌入。若实际 symbol 使用实协向量，后复合 Complex.reCLM 即取回这个真实系数和。
3. 局部相等保留真实 k 阶导数。D^k(D(ofReal ∘ S)) 的范数恰等于 D^{k+1}S 的范数。用有限和的真 (k+1) 阶导数公式和三角不等式，标量权的范数恰为 |m_l|w/w_l，得到细界。程序中的 k=0 仍用同一个 norm_iteratedFDeriv_zero 规约。
4. 第一步及第三步不需要源坐标方向的基、不需要有限维，也不需要 E 完备。

## 两个独立匿名消费者

* 真实乘积。用各存活标签的同一基础载子 exp(iφ_l/w_l)，取 zpow 后作有限乘积，逐标签用 exp_int_mul 再 exp_sum。该函数在整个定义域等于头中的 a，真 fderiv 与 κ 因此相同。若原数据把共轭显式写成 conj，则对实 φ_l 先用单位模与 conj=inv。这里不替源几何证明两个祖先的图拉回是同一载子。
* 总权至多四。若 Σ|m_l|≤4，且所有存活 l 的该阶范数至多 H 且 H≥0，则 0<w/w_l≤1，精细界推出 ‖D^kκ‖≤4H。空支集时 a≡1，κ≡0，不从空集提取最小波长。w_l=w 和全部 m_l<0 同样允许。

## 真实坐标变换

在同一观察图内应把 φ_l 实例化为已经固定的完整标量 phase_l ∘ χ_l。例若 χ_l 为非线性换图，D²(phase_l ∘ χ_l) 的真 Hessian 包含 D phase_l 作用于 D²χ_l 的项。头的 k=1 右侧使用此复合的二阶范数，故不会错误抹除此项。后续要把各个 φ_l 的 (k+1) 阶费用变成常数，仍要交所有站点缓冲区、固定系数、真实 chart transition 表和有限重数；这些不出现在本候选结论中。
