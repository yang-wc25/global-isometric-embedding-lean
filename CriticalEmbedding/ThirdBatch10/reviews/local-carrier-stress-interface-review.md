# 实际局部载频送入同一应力标架

建议把下面的一步放进原 #8 的实际树实例。当前没有生产该实例的已编译声明，不再给 TB10 增加只有抽象 A、φ 的匿名测试。Issue #1 的只读快照截至 7463217162 共 778 项；比既有 659 项增加 119 项。相关命中为既有 TB10.N02/J6c/J6d。实读 Correction/Phase1 的 NativeDerivativeBounds、QuarticLowDefectBounds 与 CompactParametrix 的 LpPullback、ProjectedCokernel 公共头：分别接收已给位置场/加权表、四项低阶缺陷、Lp 测度拉回或投影；均未产生现抽样树在观察图上的实际复标量 germ。

**唯一建议的消费位置。** 在同一观察模型 V 内，取原出现树的实际标量 A、N02 净标签模型 a，记 ξ_z=Complex.reCLM.comp κ_A(z)。取 CriticalEmbedding.NewBatch01.exists_smooth_central_kernel_mixedStress_family 给出的同一中心固定核值域的实际族 L。考虑真正的两端点符号 L(y)ξ_y 和 L(x)ξ_x。把差展开为 L(y)(ξ_y−ξ_x)+(L(y)−L(x))ξ_x。Mathlib 的 map_sub、ContinuousLinearMap.le_opNorm、norm_add_le 和 Complex.reCLM_norm=1 即给

‖L(y)ξ_y−L(x)ξ_x‖ ≤ ‖L(y)‖·4H·dist(y,x) + ‖L(y)−L(x)‖·‖ξ_x‖。

两个 ξ 均在同一观察坐标下。从 N02/J6d 来的是第一项。第二项由实际系数/标架及 κ 的零阶界支付；原公共族只给光滑性及定义域上的识别，没有给出 h 一致的系数变化尺度。Phase1.KernelAtlasChart.coordinatePencil_eq_reading 可在 chart.domain 把公共符号与实际 normedMixedStressPencil 识别，输出坐标在同一固定纤维。原始 (B x).ker 和 (B y).ker 属不同 Lean 类型；不能把变值域上的两个 CLM 直接相减。NewBatch01.mixedStressAngularPencil 只固定 B 即可支付上述第一项，完整两项的价值在于使用原 #8 同一次安装的移动标架。额外套一遍 CLM 三角不等式不能生产这种安装。

**真实导数的最小局部条件。** 若 A =ᶠ[𝓝 z] a，Filter.EventuallyEq.fderiv 给导数场在 z 的整个 germ 相等。与 A=a 的 germ 按点求取逆、相乘，得到 κ_A=ᶠκ_a；Filter.EventuallyEq.iteratedFDeriv ℝ k 后在 z 取值即得所有有限 k 的实际 jet 相等。单点结论仅用 z 的环境 germ。若净模型已在整段满足 J6d 的光滑性和 Hessian 界，转移两端变化只需 A 在两端各自的环境 germ 相等；若要沿整段直接对 A 求导，应在每个所用段点有这种 germ。证明内出现位置到净载频的全函数恒等式可重演 J6c 的 Finsupp.prod_mapDomain_index；当前 J6c/J6d 均是匿名检查，无公名可调。

**仅段上相等的反例。** 取 E=ℝ²、m=0、a≡1、w=1，A(s,t)=exp(i s t)。在 (0,0) 至 (1,0) 的整个水平线段，A=a；两者都是全局解析函数。然而 κ_A(s,0) 作用于横向单位向量 (0,1) 的值为 s，故两端协向量的差范数至少为 1。空净标签对 a 允许 H=0，显然不能把 4H·dist 界转移给 A。这个反例只针对把 EqOn 段冒充环境 germ。论文原物理载波的所有叶若确实在同一开缓冲是一个函数，便满足所需条件。

真实相位使用 SignedPencils.P04 的复二次相位时，指数模型必须先明确哪一部分给实相位。若相位 q=u+iv 本身是复数，exp(iq/w)=exp(−v/w)exp(iu/w)，衰减因子需保留在实际包络。不能把整个复指数直接等同于 N02 的单位模实相位载频。
