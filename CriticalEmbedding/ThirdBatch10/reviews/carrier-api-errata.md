# N02 首轮冻结后的 API 核对

此说明针对 5865 B 的初稿，SHA-256 为 43061a2fd2ed85c5608207b25065557a15362cbb1dd4aa05e6e438dbe7de5153。没有改动已冻结的规范源和独立检查文件。

* 固定 Mathlib 的 Analysis/Calculus/ContDiff/Defs.lean:997 给出 ContDiffAt.differentiableAt (h : ContDiffAt 𝕜 n f x) (hn : n ≠ 0)。因此供四个调用共用的 horder 应取 ((k+1 : ℕ) : WithTop ℕ∞) ≠ 0。可首先用 simp 归约自然数后继的非零性。若自动化未闭合，可从严格正性取得 ne_of_gt；不能用仅有 1 ≤ n 的证明直接充作函数的 hn。这是声明签名差异，不改变公共头或数学假设。
* Analysis/Calculus/ContDiff/Operations.lean:624 的 ContDiffAt.const_smul 首个显式参数是 c : R，随后是 hf : ContDiffAt 𝕜 n f x。初稿的 ContDiffAt.const_smul (b l) (hφ l hl) 顺序正确。
* Analysis/Calculus/FDeriv/Add.lean:122 的 fderiv_fun_const_smul 首个显式参数是 h : DifferentiableAt 𝕜 f x，随后是 c : R。结论是 fderiv 𝕜 (fun y => c • f y) x = c • fderiv 𝕜 f x。初稿的 fderiv_fun_const_smul (hd l hl) (b l) 顺序正确。与上一条的参数顺序不同。
* 复指数链式法则消去前的向量项为 c • (a • (I • L))，其中 c=(-I)*w*a⁻¹。两次 smul_smul 后系数为 ((c*a)*I)。由乘法结合交换可写成 ((-I)*I)*(a⁻¹*a)*w；a 是指数，Complex.exp_ne_zero 排除零，Complex.I_mul_I 给出 I*I=-1，结果恰为 w。该步不依赖 Hermitian 内积或对实协向量的积分，也不用对 a⁻¹ 的导数作估计。
* Analysis/Calculus/ContDiff/FTaylorSeries.lean:886 中基域是显式参数，因此首稿的 hlocal.iteratedFDeriv ℝ k 调用顺序正确。

以上是逐字源代码和代数审查；实际首轮编译诊断和修复结果以项目主控的原生日志为准。
