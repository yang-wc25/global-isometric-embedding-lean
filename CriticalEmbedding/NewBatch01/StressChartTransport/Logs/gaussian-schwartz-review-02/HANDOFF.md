# 原 #8 Gaussian / Hermite / Schwartz 实际桥接的只读证明交接

本文件细化原 #8 已登记的 Q01.04d–g / Q01.05a–h，不新增认领、Lean 公名或假设，不改原 owner 路径。它是数学证明与固定源码接口核查；本轮 Lean、Lake、完整类型及 #print axioms 执行均为零。有限 occupation 源码已有具体定义和定理，但本文的实际测度、物理评价、酉交织和完备化尚未集成为 Lean 证明。Theorem 1 仍 OPEN。

固定论文：yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d，TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab。所查段落 2631–2711。固定 Mathlib：56a005855ea17e0b0958f73ec801ae140b0a1679；Lean 4.35.0 / eb6cafb7290e8bd5f2937522d8d804f58f02bafc。项目只读基线 29a30878ba1051788a94edca2d887d8459144842。SOURCE_EVIDENCE 记录逐文件身份；源码取回与哈希核对不等于编译。

记 \(\|c\|_{[l]}^2=\sum_\alpha(1+|\alpha|)^{2l}|c_\alpha|^2\)，\(l\ge0\)；rapid 表示每个非负整数 grade 有限，因向上取整也控制全部非负实数 grade。

## 1. 原有依赖边与本次精化

| 原节点 | 必须生产的实际对象 | 本次给出的证明 |
|---|---|---|
| Q01.04d | 同一缩放评价后的实际 Gaussian L² 正交族 | Rodrigues、三项可积的全线 IBP、Fubini；不预设 Parseval |
| Q01.05a | 同一 Gaussian 测度与同一 Hermite 族的零正交补 | 方向矩、指数级数、有限正测度 charFunDual 唯一性 |
| Q01.04f/g | 同一 vacuum、保持总次数的酉模态旋转与实际 curl | 原矩阵的一次激发表示为 Z 的转置；逐次数块构造 |
| Q01.05b/c | 物理 Schwartz 半范数与 occupation grades | 显式 L_j 与 J(s)；直接构造 SchwartzMap，不假定其完备实例 |
| Q01.05e–h | 同一个全阶线性逆、两行方程、一个小除数损失 | 固定除数和固定 primitive；N−1/N/N+1 截断与级数尾估计 |

原蓝图及合同：[PROOF_BLUEPRINT](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L44)。原 I04/P04 的同点几何、真实 T₁/左右标架、共同窗口与 (A) 采样生产者保持原属、保持 OPEN；本文不把这些已描述对象当作已经形式化取得。

## 2. 实际测度与唯一缩放评价

先在白化后的实坐标 E=Fin n→ℝ 中工作。默认 Pi 范数是上确界范数，所以密度写成坐标平方和：
\[
 \rho_m(y)=(m/\pi)^{n/2}\exp(-m\sum_i y_i^2),\quad
 \nu_m=\mathrm{volume.withDensity}(\mathrm{ENNReal.ofReal}\circ\rho_m),
 \quad m>0.
\]
固定 Mathlib 的 GaussianFourier.integrable_cexp_neg_mul_sum_add 及 integral_cexp_neg_mul_sum_add，在 b=m、线性项为零时给出可积性与积分 (\pi/m)^{n/2}。取实部、处理正实数幂，得到 ∫ρ_m=1；ofReal_integral_eq_lintegral_ofReal 和 withDensity_apply 给 ν_m(univ)=1。也可用 EuclideanSpace 上 integral_rexp_neg_mul_sq_norm，再按同源文件实际使用的 PiLp.volume_preserving_toLp 运输。绝不把 Pi 的 sup norm² 直接当成坐标平方和。n=0 的空积也适用。
[GaussianFourier 238–330](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Gaussian/FourierTransform.lean#L238) · [非负积分转换](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L739)

令 s=√(2m)>0。只构造一个具体复线性映射
\[
 T_m(P)=\big[y\mapsto P(sy_1,\ldots,sy_n)\big]_{L^2(\nu_m)}.
\]
对单项式 cX^α，模平方乘 ρ_m 是常数乘 ∏_i y_i^{2α_i}e^{-m y_i²}。integrable_rpow_mul_exp_neg_mul_sq 取非负偶整数次数，Integrable.fintype_prod 支付可积性。MvPolynomial.induction_on' 用单项式与加法覆盖所有多项式；memLp_two_iff_integrable_sq_norm、MemLp.toLp、toLp_add、toLp_const_smul 与 coeFn_toLp 给出映射和它的实际积分代表。可积性在这里由 m>0 推出，不能作为额外全多项式假设传入。
[矩可积](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L96) · [有限积](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Pi.lean#L67) · [Lp 代表元](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L109)

原 #8 normalizedHermite 是 He_k/√(k!)；tensorHermiteMode_span_totalDegree 给其多元张成。对原等式施加 Submodule.map T_m，使用 map_span；任意 P 取 D=P.totalDegree，mem_restrictTotalDegree 支付成员资格。这不需要先证明 T_m 单射，也不需要重做有限 Hermite 张成。
[已发表有限张成](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/HermiteTensorSpan.lean#L112) · [map_span](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Span/Basic.lean#L73)

对每个实连续线性泛函 L 和 k∈ℕ，选同一个评价映射的输入
\[
 P_{L,k}=\left(\sum_i \frac{L(e_i)}s X_i\right)^k.
\]
LinearMap.sum_single_apply 与 s≠0 给 T_m(P_{L,k}) 的代表恰为 L(y)^k。方向矩由同一个实际 Hermite 评价张成推出，不能暗中将 s 设成 1。
[坐标线性展开](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Pi.lean#L179)

## 3. 正交归一性先于完备性

取一维 w(t)=(2π)^{-1/2}e^{-t²/2}，He_k 为概率论惯例的首一 Hermite 多项式。固定 Mathlib 的 Polynomial.deriv_gaussian_eq_hermite_mul_gaussian 给 w^(j)=(-1)^j He_j w。对任意多项式 p 连续做 j 次全线分部积分：
\[
 \int He_j(t)p(t)w(t)\,dt=\int p^{(j)}(t)w(t)\,dt.
\]
每次应用 integral_mul_deriv_eq_deriv_mul_of_integrable，必须证明 uv′、u′v、uv 三项可积，且在对方拓扑支撑上有指定导数。这里所有函数全线光滑，三项均为多项式×Gaussian，由前节矩可积结论支付。该 API 内部处理端点趋零，不应省略 uv 可积性，也不必重复增加边界极限前提。
[Rodrigues](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Polynomial/Hermite/Gaussian.lean#L38) · [全线 IBP 精确前件](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean#L1369)

令 p=He_k。j>k 时积分为零，j=k 时为 k!，j<k 时交换指标。因此
\[
 h_\alpha(t)=\prod_i He_{\alpha_i}(t_i)/\sqrt{\alpha_i!},\qquad
 \int\overline{h_\alpha}h_\beta\,d\gamma_n=\delta_{\alpha\beta}.
\]
多维公式由真实可积有限积的 Fubini 得到。t=√(2m)y 把 ν_m 推为 γ_n，故同一 T_m(tensorHermiteMode α) 正交归一。此处只使用 Gaussian 归一化、IBP 与有限积，不用 Parseval 或先假定 ladder 的 Hilbert 范数公式。Hermite 首一/次数已有 Polynomial.hermite_monic、natDegree_hermite；有限代数张成仍直接复用原 #8。
[Hermite 定义和首一性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L109)

## 4. 密度：直接使用有限正测度，无需粗糙函数的点态反演

设 u∈L²(ν_m) 垂直于实际 Hermite 族。由第 2 节张成，对每个 L、k 有 ∫conj(u)L^k dν_m=0。Submodule.mem_orthogonal' 选这个内积顺序，L2.inner_def、L2.integrable_inner 以及 coeFn_toLp 给字面积分。由于 L^k 实值，integral_re、integral_im 分别给 v=Re u、v=Im u 的实方向矩为零；共轭造成的虚部负号不影响零。实虚分量在方向矩这一步分开，不将 Re(Fourier u) 错认作 Fourier(Re u)。
[正交内积顺序](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Orthogonal.lean#L57) · [实虚部积分](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L165)

对固定 L，GaussianFourier 可积公式的线性项取 ±2L，得 e^{±2L}∈L¹(ν_m)。ProbabilityTheory.integrable_exp_mul_abs 给 e^{2|L|}∈L¹。v∈L²，而 e^{|L|}∈L²，所以 MemLp.integrable_mul 给 |v|e^{|L|}∈L¹。逐项取
\[
 F_k(y)=v(y)(iL(y))^k/k!,\qquad
 b_k(y)=|v(y)|\,|L(y)|^k/k!.
\]
NormedSpace.expSeries_div_hasSum_exp 给逐点 HasSum，∑b_k=|v|e^{|L|}。所有 F_k 对 ν_m 几乎处处强可测，范数 ≤b_k；hasSum_integral_of_dominated_convergence 因而给逐项积分。每项由方向矩为零，故
\[
 \int v(y)e^{iL(y)}\,d\nu_m(y)=0.
\]
该证明对每个 L 单独进行，不需要对无界 L 集合的统一指数矩，也不需要多变整函数恒等定理。
[双侧指数矩](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Moments/IntegrableExpMul.lean#L174) · [指数级数](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Algebra/Exponential.lean#L640) · [级数积分](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L78)

置 w_±=(±v).toNNReal∈ℝ≥0，μ_±=ν_m.withDensity (y↦(w_±(y):ℝ≥0∞))。由有限 ν_m 上 L²⊂L¹、Integrable.real_toNNReal、lintegral_coe_eq_integral，isFiniteMeasure_withDensity 直接给两次有限正测度实例。charFunDual_apply 的核恰是 exp(+L(y)*I)。integral_withDensity_eq_integral_smul₀、(w_+:ℝ)−(w_-:ℝ)=v 及单位模核的可积性把前一等式变成 charFunDual μ_+=charFunDual μ_-。不要对复符号密度直接安装正测度实例。
[有限带密度测度](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/WithDensity.lean#L149) · [密度积分](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L296)

E 是完备、第二可数的实 Borel 赋范空间，故 Measure.ext_of_charFunDual 给 μ_+=μ_-；withDensity_eq_iff_of_sigmaFinite 给 w_+=w_- a.e.，于是 v=0 a.e.。分别处理实、虚部，再用 Lp.eq_zero_iff_ae_eq_zero 得 u=0。该路线同时适用于默认 Pi 范数，完全避免对仅 L¹ 的 uρ 调用要求 ContinuousAt 或 Schwartz 的 Fourier 反演。
[特征函数唯一性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean#L462) · [密度唯一性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/AEEqOfLIntegral.lean#L206)

到这里实际族的零正交补和第 3 节正交性是两项独立付款。HilbertBasis.mkOfOrthogonalEqBot、hasSum_repr、hasSum_inner_mul_inner 直接提供其 Hilbert 基、展开及 Parseval。原 #8 的纯代数 linearIndependent 不能单独替代这两项。
[Hilbert 基构造](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L555) · [展开与 Parseval](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445)

## 5. 物理乘子、Jacobian 与不同函数空间

从第 2 节的 Pi 坐标转为物理欧氏模型时，显式使用 PiLp 的 toLp 2、其连续线性等价和 volume_preserving_toLp；同一坐标函数可运输，但两个默认范数不能直接视为相同。以下 |Y| 与 |t| 都是欧氏范数。

未白化的物理坐标中，Q=Im H>0、R=Re H，m>0，令 T=√(2m)Q^{1/2}。有
\[
 d\nu_{m,Q}=(m/\pi)^{n/2}\sqrt{\det Q}\,e^{-mQ[Y,Y]}dY,\quad
 C(Y)=(m/\pi)^{n/4}(\det Q)^{1/4}e^{imR[Y,Y]/2-mQ[Y,Y]/2}.
\]
|C|²dY=dν_{m,Q} 且 C 无零点，因此乘 C 是 Gaussian L² 到 Lebesgue L² 的满等距，逆为除 C。若 ψ_α=(2π)^{-n/4}h_α(t)e^{-|t|²/4}，实际物理正交基是
\[
 (U\psi_\alpha)(Y)=|\det T|^{1/2}e^{imR[Y,Y]/2}\psi_\alpha(TY)
                 =C(Y)h_\alpha(TY).
\]
U 作用于 Lebesgue 表示中的 ψ；不能用同一表达式把裸多项式 h 当成 Lebesgue L² 函数。论文白化后的 C_m 不写 det Q 是因为已换变量；回到物理 Y 必须保留 Jacobian。

物理 Schwartz 输入 f 除 C 后得到 Gaussian 加权空间中的 g。g 通常不是普通 Schwartz 函数：例如 R=0、Q=1、f=e^{-mY²/4} 时，g 为常数倍 e^{mY²/4}。其 occupation grades 有限要由物理共轭的数算子证明，不能对 g 直接取普通 p_j。

在 t 的 Gaussian 多项式表示里 a_i=∂_i、a_i†=t_i−∂_i。乘标准 Gaussian 平方根后，在 Lebesgue 表示里分别是 ∂_i+t_i/2、−∂_i+t_i/2。两种表示的 adjoint 等式先在多项式核心上证明，不先声称未证的无界闭算子域一致。
[论文实际白化与乘子](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2643)

## 6. 显式 occupation → 物理 Schwartz 阶数

本节 n≥1，符合最终大维数范围。标准一维归一化 ψ_k 满足
\[
 t\psi_k=\sqrt{k}\psi_{k-1}+\sqrt{k+1}\psi_{k+1},\quad
 2\psi'_k=\sqrt{k}\psi_{k-1}-\sqrt{k+1}\psi_{k+1}.
\]
第 3 节的真实 ON 现在允许计算 ‖ψ′_k‖₂²=(2k+1)/4。FTC 与 Cauchy–Schwarz 给
‖f‖∞²≤2‖f‖₂‖f′‖₂，因而 ‖ψ_k‖∞≤(2k+1)^{1/4}。

对 |β|,|γ|≤j，t^β∂^γ 是长度 ≤2j 的 ladder word 的有限线性组合；每次至多改变总次数 1。张量积的末项 sup 范数给
\[
 p_j(\psi_\alpha)\le B_{j,n}(1+|\alpha|)^{j+n/4},
 \quad p_j(f)=\max_{|\gamma|\le j}\sup_t(1+|t|)^j|\partial^\gamma f(t)|.
\]
常数只依赖 j,n。总次数 q 的多指标数 ≤(q+1)^{n−1}：前 n−1 个坐标各在 0,…,q，末坐标由总和确定。定义
\[
 L_j=j+\lceil3n/4\rceil+1.
\]
Cauchy–Schwarz 后剩余壳级数的幂满足
n−1+2j+n/2−2L_j≤−3。因此对每个有限和
\[
 p_j\!\left(\sum_\alpha c_\alpha\psi_\alpha\right)
 \le C_{j,n}\left(\sum_\alpha(1+|\alpha|)^{2L_j}|c_\alpha|^2\right)^{1/2}.
\]
同样给出绝对加权导数级数的可求和上界；无需最优 Hermite sup 渐近式或全局 Sobolev 定理。

在物理模型中直接共轭每个 word：
\[
 U^{-1}Y_\ell U=(T^{-1}t)_\ell,\quad
 U^{-1}\partial_{Y_\ell}U=\sum_iT_{i\ell}\partial_{t_i}
       +im(RT^{-1}t)_\ell.
\]
word 长度保持，所以同一 L_j 仍适用，常数依赖实际窗口。不可先写 p_j(Uf)≤C p_j(f)：二次 chirp 的导数会增加坐标乘法，必须按总 word 长度估计。

## 7. 物理 → occupation 的显式阶数与实际 SchwartzMap

标准 Lebesgue 表示的数算子
\[
 N=-\Delta+|t|^2/4-n/2,\quad N\psi_\alpha=|\alpha|\psi_\alpha.
\]
对于 Schwartz f 和整数 s≥0，对每个模态分部积分，再用已建立的 Parseval，
\[
 \|c(f)\|_{[s]}=\|(1+N)^s f\|_2.
\]
(1+N)^s 的每个正则序单项式中，多项式次数与导数阶数之和 ≤2s。取
\[
 J(s)=2s+\lfloor n/2\rfloor+1.
\]
因为 J(s)−2s>n/2，(1+|t|)^{2s−J(s)} 平方可积，所以
\[
 \|c(f)\|_{[s]}\le C_{s,n}p_{J(s)}(f).
\]
非整数 grade 可向上取整。物理 UN U^{-1} 的同类 word 长度也 ≤2s，故无需增大上述 J(s)，只改变窗口常数。正反向都只对 Y 求导，不取采样点、材料参数或特征向量的导数。

固定 Mathlib 的 SchwartzMap 结构只有 toFun、smooth′、decay′ 三字段。此次未找到并且不假设现成的 SchwartzMap CompleteSpace 实例。可直接令 f=∑α cα Uψα：

- 第 6 节的绝对一致导数上界给每个 r 的可求和 v_r(α)。
- 根命名 contDiff_tsum 取 𝕜=ℝ、值域 ℂ、N=(⊤:ℕ∞)，给 smooth′；它只需要值域 ℂ 完备，不需要 Schwartz 空间完备。
- iteratedFDeriv_tsum_apply 给实际高阶 Fréchet 导数的逐项等式。加权三角不等式给 decay′。
- 由同一可求和上界，任意总次数截断尾在每个 p_j 都趋零。取 k=⌊n/2⌋+1，由
  \(\|S_N-f\|_2\le\|(1+|\cdot|)^{-k}\|_2\,p_k(S_N-f)\to0\)，
  直接与 Hilbert 基展开的 L² 极限唯一性识别为同一元素。这里 f 是由同一系数级数构造的函数，不另选各阶极限。

一致收敛可直接调用 tendstoUniformly_tsum；该定理使用一般指标的 Finset 部分和过滤器，适用于所有多指标 α。对带权高阶导数也使用同一可求和上界。若直接使用此名，应显式导入 Mathlib.Analysis.Normed.Group.FunctionSeries，因为 SmoothSeries 的该导入为非 public。norm_tsum_le_tsum_norm 的可求和范数前件由上述估计支付。
[一般指标的一致级数](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/FunctionSeries.lean#L91) · [级数范数](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L149)

[实际平滑级数 API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/SmoothSeries.lean#L189) · [SchwartzMap 三字段](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L75)

为对应其 Fréchet 半范数，在 EuclideanSpace 标准单位基上将 r 重多线性导数展开。坐标值的最大范数 M_r 满足 M_r≤‖D^r f‖≤n^r M_r。C∞ 的混合偏导对称性把有序基 word 与多指标偏导对应。于是
q_{k,r}:=sup_x |x|^k‖D^r f(x)‖≤n^r p_max(k,r)(f)。
反向由 (1+|x|)^j 的有限展开，或已有 one_add_le_sup_seminorm_apply，得
p_j(f)≤2^j max_{k,r≤j}q_{k,r}(f)。
若使用普通 Fin n→ℝ 的 sup 范数，控制论文欧氏权重的反向界再乘 max(1,√n)^j。有限坐标展开用 OrthonormalBasis.sum_repr、MultilinearMap.map_sum/map_smul_univ；算子范数门用 ContinuousMultilinearMap.opNorm_le_bound 与 le_opNorm。对尚未包装成 SchwartzMap 的 C∞ 函数，用 DifferentiableAt.iteratedFDeriv_succ_apply_left' 逐槽读导数，再用实 C² 的 ContDiffAt.isSymmSndFDerivAt 对光滑后缀做相邻换位。不能拿只适用于解析函数的高阶对称性接口来暗加实解析前提。
[多线性算子范数](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean#L415) · [逐槽导数](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/FTaylorSeries.lean#L835) · [实 C² 对称性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Symmetric.lean#L534)

这些只改变有限常数，不增加 grade 或 h 的损失。n=0 的退化有限指标情形可单列；本文显式 L_j 的证明已声明 n≥1。
[半范数控制](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L413)

## 8. 同一物理两行与两次不同的模态旋转

保持同一 ξ,H,B,X_j,f_j。白化后的 HX_j=f_j 使 B 列零阶项抵消；H\bar X_j−\bar f_j=2i\bar X_j 使共轭列成为 −D_Xj†。因而
\[
 \ell_jT_1\!\left(C_m(BA+\bar B D)\right)/C_m
       =D_{X_j}A-D_{X_j}^\dagger D .
\]
t=√(2m)y 后 D_X 与 D_X† 都带同一 √(2m)。实际 kernel/left-readout 识别仍需原几何接口，不能只凭形式 Gaussian 行命名推断。

取数据 curl F=D_1g_2−D_2g_1。相应作用于 D 的算子
\[
 L=D_2D_1^\dagger-D_1D_2^\dagger
   =im\left(\mathrm{tr}Z+\sum_{ij}Z_{ij}a_j^\dagger a_i\right),
 \quad Z=2i(X_1\bar X_2^t-X_2\bar X_1^t).
\]
对一次激发 a_k†1，和式为 ∑_j Z_kj a_j†1，所以系数列表示是 Z^T。它仍 Hermitian、与 Z 同谱。用 Z^T 的酉特征基旋转 creators；其 adjoint annihilators 同时旋转，vacuum 不变，CCR 不变。由第 3 节的原基 ON、第 5 节多项式核心上的实际 adjoint 和旋转后 CCR，反复将湮灭算子移向同一真空，得到内积 δ_{αβ}α!；归一化后旋转族仍 ON。旋转后的 creation 是原 creation 的线性组合，所以仍留在同一有限总次数块；元素数与原基相同，故成为该空间的酉基。逐次数扩张保持所有 grade。这里是 Fock 模态旋转，不是把复矩阵当成真实 ℝ^n 变量替换，也不需平滑选择谱特征向量。

原几何必须生产两列矩阵 \(\mathsf X=[X_1\ X_2]\) 的满复列秩。同点有
\(Z=\mathsf X\left(\begin{smallmatrix}0&2i\\-2i&0\end{smallmatrix}\right)\mathsf X^*\)，
所以恰有一正一负非零谱，且 \(\lambda_+|\lambda_-|=4\det(\mathsf X^*\mathsf X)\)。此满秩与共同窗口义务仍在原生产者，本文不将其证明抹去。

除数是 im[(p+1)λ_++(q+1)λ_-]，spectator eigenvalues 为零，trace shift 必须完整保留。条件 (A) 取 j=p+1、i=q+1，给
\[
 |z_\alpha|^{-1}\le (|m|\,|\lambda_-|\,h^\eta)^{-1}(p+1)^2.
\]
得到 D 后，定义 g′_i=g_i+D_i†D，才对仅含导数的兼容方程 D_iA=g′_i 作固定 GL₂(ℂ) 行正交化，并作第二次保持总次数的酉模态旋转。两次模态旋转可不同；都必须使用同一真实 vacuum/评价空间。

### 不能提前作任意复行剪切：显式边界例

令 X₁=e₁、X₂=e₂+(i/2)e₁，则
\[
 Z=\begin{pmatrix}2&2i\\-2i&0\end{pmatrix},\quad
 \lambda_\pm=1\pm\sqrt5,\quad r=(3+\sqrt5)/2.
\]
设 s=(3−√5)/2，则 (jr−i)(js−i)=i²−3ij+j² 是非零整数。若 |jr−i|<1，则 |js−i|≤(√5+1)j；其余情形平凡。因此所有 j≥1、i∈ℤ 都满足
|jr−i|≥1/((√5+1)j)≥εj^{-2}，ε=1/(√5+1)。
原比值的全阶非共振有明确付款。复剪切 X₂→X₂−(i/2)X₁=e₂ 后 λ′=±2、r′=1，p=q=0 的 shifted divisor 为零。

原因是 D_{SX}=S D_X，而 D_{SX}†=\bar S D_X†。对整个未修正两行使用同一个一般复 S 不会得到相同伴随列，也不保原 (A)。对已修正的纯导数方程，curl compatibility 只乘 det S，故论文的后置正交化顺序成立。本例只否定错误的预先剪切，不是原论文或 Theorem 1 反例。

## 9. 固定除数与固定 primitive 的截断兼容性

P_N 投影到总次数≤N，约定 P_{−1}=0。同时截断两条原输入 g，不截断为不同的右端。全阶条件 (A) 给同一分母上的单一线性 division；原 #8 occupationDivision 与 occupationPrimitiveCoeff 已给出可复用的字面规则。primitive 在两个活跃占据均为零的每个 spectator 槽取零，否则选第一个非零活跃槽。

对 N′≥N，同一规则构造的有限解满足
\[
 F(P_Ng)=P_{N-1}F(g),\quad
 D_N=P_{N-1}D_{N'},\quad
 g'_{i,N}=P_Ng'_{i,N'},\quad
 A_N=P_{N+1}A_{N'}.
\]
第一个式子用 annihilation 降一阶；division 和两次模态旋转保持总次数；creation 升一阶；固定 primitive 也升一阶。不能把每个投影都写成 P_N，也不能假设截断与导数交换。N=0 时 curl 为零，D_0=0、A_0 次数≤1；有限原合同 N=D+1 对应解次数 (D+2,D)。

原 #8 有限逆当前接收给定对角坐标 hdiag。finiteDiagonalCurlInverse_basis 使同一谱的不同 cutoff 在公共基向量上完全相同，但 actual degree-wise unitary 与物理交织仍须支付，不能用 hdiag 当作真实几何已经提供。
[有限谱逆](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/HermiteFiniteCurlInverse.lean#L44) · [固定 primitive](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/OccupationPrimitive.lean#L54)

各阶段价格为：数据 curl 降算子半级；division 两级；corrected rows 的 creation 再半级；primitive 无额外 grade。固定 h>0 后，
\[
 \|A_{N'}-A_N\|_{[l]}+\|D_{N'}-D_N\|_{[l]}
 \le C_lh^{-\eta}\sum_i\|(P_{N'}-P_N)g_i\|_{[l+3]}\longrightarrow0.
\]
原 OccupationLadderChecks 的平方能量指数 k 对应 grade k/2；不得把 k→k+1 误算整一级。OccupationDivisionChecks 对任意权 w 提供输出可求和及二次能量界，避免对不收敛 tsum 作不等式操作。
[全阶 division](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/OccupationDivisionChecks.lean#L123) · [半级 ladder](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/29a30878ba1051788a94edca2d887d8459144842/CriticalEmbedding/Correction/Phase1/OccupationLadderChecks.lean#L104)

可直接按统一系数公式定义全阶 A,D，再用上述 bounds 证明每个 grade 有限；或在各加权 ℓ² 完备空间取极限，并用其到无权 ℓ² 的连续嵌入识别为同一序列。第 7 节直接 SchwartzMap 构造给同一物理函数。半级连续性让有限两行方程传到极限，不新增 h^{-η}。

逐 cutoff 任取一致有界右逆并不足以证明其收敛：L:ℂ²→ℂ，L(z,w)=z，R_N z=(z,(-1)^N z) 的范数均为 √2 而不收敛。因此原有限参数平滑族的 L*(LL*)^{-1} 不能未经比较就替代本文所有 N 的固定 canonical inverse。两种右逆各服务原有用途，不应混拼。

## 10. 一次小除数损失、窗口常数与开放状态

将第 6、7、9 节相接，对每个物理输出 j 可取
\[
 p_j(C_{\rm ker})
 \le C_{j,n,\mathrm{window}}h^{-\eta}
      \sum_{i=1}^2p_{\,J(L_j+3)}(\ell_i\phi).
\]
h^{-η} 的幂不随输出 j 增长；j 的增加只改变有限输入阶数和常数。加上原 g 项时可用 0<h<1、η>0，从而 h^{-η}≥1（或用 (A) 在 j=1 的上界）；不能在每个外层 seminorm 估计中重复计算小除数因子。

常数一致需要实际窗口对 Q、Q^{-1}、R、B、左右读取/标架、两 X 联合矩阵的算子范数上界与 Gram 正下界，以及 |λ_-| 的正下界提供共同控制；1≤|m|≤4。只列 Q/R/m 有界不足以控制二行逆。所有参数在此采样后固定，求导仅为物理 Y。材料/角参数的有限逆光滑依赖另由固定有限系数空间的 Gram 右逆处理，本段没有通过求导全阶小分母获得该结论。

m<0 从正 |m| 的完整真实方程共轭：forcing、carrier、C、B/共轭B 与解一并共轭，谱分母绝对值保持。不能直接把负 m 代入 e^{-m|Y|²} 或 √(2m)。

本次独立数学核验未发现这些步骤的反例，已给上述显式证明链和静态接口；这不等于 Q01.05 已在 Lean 中闭合。原 owner 尚须实际构造/集成：测度与评价、正交与完备、保持次数的两个酉交织、实际 T₁ 等式、SchwartzMap 级数与统一窗口实例。相邻 I04/P04 几何生产者、同一样本的 (A)、后续全 n 行逆与有限 V 的共同输出也仍开放。本文无新增 axiom/sorry/admit，且没有通过新增假设缩小 Theorem 1。

相对未发布的 v1 草稿，本版只修正 NNReal 减法的实数 coercion、a.e. 强可测措辞与内部引用，并补充固定 API、同一 L² 极限、Pi/欧氏运输及实际两列窗口条件；没有改动 L_j、J(s)、截断次数或一次小除数结论。

本窗 AH39 四个已认领候选仍未编译；最后实际 B01 证明发布仍 AH38。原执行器最近一次手动恢复检查 2026-12-06 05:43:17 UTC，仅尝试 pwd，仍在创建进程前 HTTP 502，无 Lean 退出码。继续原三直属；无新团队、孙代理、分支、强推、定时任务或自动唤醒。
