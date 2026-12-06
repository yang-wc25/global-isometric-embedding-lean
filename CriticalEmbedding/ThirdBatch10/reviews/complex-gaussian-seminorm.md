# P04 复二次波包的实际 Schwartz 半范数

**归属。** Issue 7462299636/7462351158 的 T8-D 精确头是实幅 G(x)=exp(−‖x‖²/2) 的 bundled SchwartzMap。两处明确保留“原#8的同m/H复真空、白化/Jacobian、chirp、归一化、Hermite完备性、物理Schwartz识别”。7461121340 同样保留原 #8 的实际 Gaussian/chirp；7452770607 的 B01 Gaussian–Hermite–Schwartz 是给原 owner 的数学交接。故建议下式作为可实现的原 owner 补充，不在 TB10 新认领同一表述。

**定量结论。** 令 q=SignedPencils.P04.quadraticPhase ξ H、H 对称、σ>0、Im(H x x)≥σ‖x‖²。实基域的实际复包 F(x)=exp(i q(x)) 有 Schwartz 实现。若 B=1+‖ξ‖+‖H‖、m 是权、k 是导数阶，则一组不优化但明确的数为

p_{m,k}(F) ≤ k! Bᵏ 2ᵏ max(1,(m+k)! (2/σ)^(m+k))。

P04.quadraticPhase 的原输入已经是 ξ : E →L[ℝ] ℝ 与 H : E →L[ℝ] (E →L[ℝ] ℂ)。上式的 ‖H‖ 正是这个实双线性映射的嵌套算子范数，‖ξ‖ 为实协向量算子范数。若几何生产者给的是特定标架中的矩阵条目 sup、Frobenius 或 ℓ² 算子范数，必须另给该矩阵读成上述双线性 CLM 的范数比较，不能写成定义相等。

此处 p 是 SchwartzMap.seminorm ℝ m k（取复标量 seminorm 也给同一实值界）。不需要先有任何 F 的 jet 假设。给定定量 σ 时甚至不需有限维；若只给严格正定，有限维单位球紧致可取 σ，E=0 单列可取任意正数。

**短证明。** 写 r=‖x‖、G=exp(−σr²/2)，J_k=‖DᵏF(x)‖。P04.quadraticPhase_im 与 Complex.norm_exp 给 J₀≤G。P04.quadraticPhase_hasFDerivAt 和 HasFDerivAt.cexp 给 D F = F • L，L(x)=i(Dξ+H x)（Dξ 表示 ξ 的实到复复合）。因此 ‖L(x)‖≤‖ξ‖+‖H‖r，‖DL(x)‖≤‖H‖，L 的所有真二阶以上导数为零。固定库 ContDiff/Bounds.lean 249 的 norm_iteratedFDeriv_smul_le、FTaylorSeries.lean 934 的 norm_iteratedFDeriv_fderiv，配合 Basic.lean 135 的 iteratedFDeriv_const_of_ne，将 Leibniz 和保留 i=k 和 i=k−1 两项：

J₁ ≤ (‖ξ‖+‖H‖r)G，J_{k+1} ≤ (‖ξ‖+‖H‖r)J_k+k‖H‖J_{k−1}（k≥1）。

归纳得 J_k≤k! Bᵏ(1+r)ᵏG：两项分别至多 k! B^(k+1)(1+r)^(k+1)G，k≥1 时 2k!≤(k+1)!。r≤1 时 rᵐ(1+r)ᵏG≤2ᵏ；r≥1 时 ≤2ᵏ r^(2(m+k))G，用 Real.pow_div_factorial_le_exp (0≤σr²/2) (m+k) 即得显示界。SchwartzMap 中的 smooth' 由 P04.quadraticPhase_contDiff、左常数乘及 ContDiff.cexp 支付；对每个 m,k 用这个全域数给 decay'，随后 SchwartzMap.seminorm_le_bound 以同一个数给 bundled p_{m,k}。对非对称 H 可先取对称部，但此条不需要扩展表述。

**负标签。** 对同一波包作真正共轭，有 conj(F)=exp(i(−conj(q)))，故负标签 ξ⁻=−ξ、H⁻(u,v)=−conj(H(u,v))。Im(H⁻(x,x))=Im(H(x,x)) 仍有同一 σ 下界，共轭和整体负号都是等距的，ξ、H 算子范数相同。仅作 H↦−H 会反转衰减，不能充作负标签数据。

**复用途径的边界。** 定性构造可拆成 exp(i Re q) 乘 exp(−Im q)。Function.HasTemperateGrowth.comp、Complex.hasTemperateGrowth_exp_mul_I 和 SchwartzMap.smulLeftCLM 支付前者乘到已知 SchwartzMap 上；若通过实正定二次型的平方根 L 识别 Im(H x x)=‖Lx‖²，则 SchwartzMap.compCLMOfContinuousLinearEquiv 及 T8-D 可供后者。公开的定性乘子/拉回连续性只给存在的 seminorm 常数，未把实际常数写成上面 σ、‖H‖、‖ξ‖ 的函数。直接递推无需选自伴正平方根、全局白化或参数光滑选取。这仅是实变量波包的每阶估计，实际参数导数、带权 L² Jacobian 与两行逆仍由相应原节点支付。未写 Lean body、未原生验证。
