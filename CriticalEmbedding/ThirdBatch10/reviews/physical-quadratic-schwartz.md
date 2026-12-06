# 复二次高斯的 Schwartz 身份

固定 P04 的 `exists_smooth_marked_phase_hessian` 产生复对称矩阵 H，满足选定列的 HX=F，并对所有非零实向量 v 有 `0 < imagGraphValue H v`。其 `quadraticPhase` 给带任意实线性项的复值相位及真实导数。T8-D 的 `CriticalEmbedding.ThirdBatch08.exists_schwartz_gaussian E` 产生逐点等于 exp(−‖x‖²/2) 的实 Schwartz 函数。所核过的项目源码及固定依赖中未找到直接以 P04 的 H 为输入、交付完整复高斯 Schwartz 函数的同型声明。构造的几步均有现成接口。

| 真实输入 | 可直接复用的操作 |
| --- | --- |
| 对称 H 的实矩阵 Qᵢⱼ=(Hᵢⱼ).im | P04 的 `imagGraphValue H v` 定义上等于 v·Qv。`Matrix.PosDef.of_dotProduct_mulVec_pos` 从对称性和严格实测试得 Q.PosDef，B06 `PhysicalGram.lean` 第 44–65 行已使用这个转换。`Matrix.PosDef.isStrictlyPositive` 和 `CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt` 给出 S=CFC.sqrt Q 的可逆性和 Q=S²，`CFC.sqrt_nonneg` 给自伴性。转到实 EuclideanSpace 后有 ‖Sy‖²=y·Qy；有限维线性等价升为 `LinearEquiv.toContinuousLinearEquiv`。 |
| 白化映射 S 为实连续线性等价，m>0 | 将 T8-D 的实证人按 y↦√m·Sy 拉回，用 `SchwartzMap.compCLMOfContinuousLinearEquiv`，逐点公式是同名 `_apply`；以 `SchwartzMap.postcompCLM` 和 `Complex.ofRealCLM` 转到复值。`SchwartzSpace/Basic.lean` 第 996、1024、1044 行。该操作得到的绝对值是 exp(−m·y·Qy/2)。 |
| θ(y)=m·y·Re(H)y/2 | 固定 Mathlib 的 `ContinuousLinearMap.bilinear_hasTemperateGrowth`、`Function.HasTemperateGrowth.id'`、常数与有限和/乘积规则给 θ 温和增长。`Complex.hasTemperateGrowth_exp_mul_I`（`TemperateGrowth.lean` 第 439 行）与 `Function.HasTemperateGrowth.comp` 给实际 exp(iθ) 温和增长。`SchwartzMap.smulLeftCLM` 及 `smulLeftCLM_apply_apply`（第 729、739 行）将其乘到前一复值 Schwartz 函数；用 `Complex.exp_add` 还原一个实际复指数。上述都是固定系数结论。 |

**原 owner 可用的最窄消费类型。** 给有限指标 ι、`H : Matrix ι ι ℂ`、`H.transpose = H`、`∀ v : ι → ℝ, v ≠ 0 → 0 < CriticalEmbedding.SignedPencils.P04.imagGraphValue H v` 和实数 m>0，结论为存在 `G : SchwartzMap (EuclideanSpace ℝ ι) ℂ`，对每个 y 有

\[
 G(y)=\exp\!\left(\frac{im}{2}\sum_{i,j}y_i H_{ij} y_j\right).
\]

无需把平方根、拉回等价或 Schwartz 半范数表列作额外假设。仅需白化后的高斯时可取 Q=I。负标签由共轭正标签给出；对带正虚部的原 H 直接把 m 换成负数会产生指数增长。固定 Schwartz 身份可给 B08 的真实 profile 用，但不提供对变化窗口统一的半范数价、白化 Jacobian、物理两行算子恒等式或其逆。

**认领结论。** 固定论文 2643–2657、2752–2756、3129–3136 行。原 Correction 蓝图 Q01.04a/b 将实际 H 的白化和高斯乘子对两行的约化列为本组证明任务。T8-D 的 `GAUSSIAN_REUSE.md` 明文把 actual m/H 的物理函数、chirp、归一化和白化 Jacobian 留给原 #8。Issue 7440952697、7443636223、7461121340 各自确认这一边界。因此上列类型供原 #8 接线；单独声明给定等价的高斯拉回或实二次 chirp 乘子也只会重包固定 Mathlib API。本窗不建议登记新叶。
