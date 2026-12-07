# J6e 实二次载波、归一化梯度与端点差

固定项目提交 `f31479e853d68c84181cabf7ffb9907973319449` 的 `CriticalEmbedding/ThirdBatch10/verification/candidate-snapshot-01/sources.json` 保存了完整候选。取 `IntegerCarrierQuadraticCheck.lean` 条目的 content，按 UTF-8 重算为 3127 B，Git `76db2bea3c7d21cdb9b5300b9bc08bdb150429c0`，SHA-256 `f3f480e618ac174ed3d8b1cae964aaded25720663a663e6d866412d5c28c0425`。剥掉半开字节区间 [833,3091) 恢复以下 869 B 冻结头，Git `a35acf5a767af08c5900619c6080b4f78dc4b9e4`，SHA-256 `0cdce93ab92c4817c7f36c346d9f8b3a22c68d447061e2ac79aacbb4d0e0d4b5`。围栏内保留末 LF。

```lean
import CriticalEmbedding.ThirdBatch10.IntegerCarrierJets
import CriticalEmbedding.SignedPencils.P04.QuadraticPhase
import Mathlib.Analysis.Complex.OperatorNorm

namespace CriticalEmbedding.ThirdBatch10

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℂ)
    (hSymm : ∀ u v : E, H u v = H v u) (p : E) {d : ℝ} (hd : 0 < d) :
    let a : E → ℂ := fun x => Complex.exp (Complex.I *
      (((CriticalEmbedding.SignedPencils.P04.quadraticPhase ξ H (x - p)).re / d ^ 2 : ℝ) : ℂ))
    let κ : E → (E →L[ℝ] ℂ) := fun x =>
      (-Complex.I * ((d ^ 2 : ℝ) : ℂ) * (a x)⁻¹) • fderiv ℝ a x
    (∀ x : E, κ x = Complex.ofRealCLM.comp (ξ + Complex.reCLM.comp (H (x - p)))) ∧
      ∀ x y : E, ‖κ x - κ y‖ ≤ ‖H‖ * dist x y

end CriticalEmbedding.ThirdBatch10
```

**平移后的真实相位。** 固定 `CriticalEmbedding/SignedPencils/P04/QuadraticPhase.lean` 为 3576 B，Git `eb0e87ae04438218643824521c1e28c9b9ae8d15`。其第 22–26 行定义 Q(v)=ξ(v)+(1/2)H(v,v)，并给出全局光滑性。第 30–43 行利用双线性及给定对称性，在任意 v 有 DQ(v)=ofReal∘ξ+H(v)。J6e 第 19–31 行取 u(x)=Re Q(x−p)，对同一平移用导数 id、对实部用实线性 reCLM，得到 Du(x)=ξ+reCLM∘H(x−p)。因此平移不引入额外系数，两份相同的 Hessian 交叉项恰好抵消原相位的 1/2。

**尺度。** 第 32–42 行实例化 N02 `normalized_carrier_fderiv_and_jet_bound` 的第一个结论，取唯一标签的整数重数 1、w=wavelength()=d²、k=0。d>0 给 d²>0，故 d²/d²=1。有限支撑求和化简后，N02 使用的函数逐字是 a=exp(i·u/d²)。直接求导同样给 Da=(i/d²)a·ofReal∘Du，乘头中 −i·d²·a⁻¹ 后剩下 ofReal∘Du。这里保留 P04 的实部载波。完整复指数的模为 exp(−Im Q(x−p)/d²)，随虚部的符号可小于、等于或大于 1；这个模不进入 κ。可用实线例 ξ=0、H(s,t)=i·s·t、p=0、d=1 检查：实部载波恒为 1、κ=0，而完整复指数为 exp(−x²/2)。

**差界。** 第 45–48 行按线性性相减，ξ 消去，(x−p)−(y−p)=x−y，故 κ(x)−κ(y)=ofRealCLM∘reCLM∘H(x−y)。固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Analysis/Complex/Basic.lean:317–318` 将 ofRealCLM 定义为 ofRealLI 的 CLM；`Analysis/Normed/Operator/NormedSpace.lean:53–55` 给该等距嵌入后复合保持算子范数，内层参数 g 是隐式参数。随后 `Analysis/Normed/Operator/Basic.lean:408` 的 opNorm_comp_le、`Analysis/Complex/OperatorNorm.lean:37` 的 ‖reCLM‖=1 和前一 Basic 文件第 234 行的 H.le_opNorm 给 ‖κ(x)−κ(y)‖≤‖H‖·dist(x,y)。此处 ‖H‖ 是原实双线性 CLM 的算子范数。

**边界。** x=y 时两端均为 0。E 为零维时 ξ、H 都是零映射，故 κ 恒零。当 H=0 而 ξ 任意时 κ 为常场。固定 Mathlib `Data/Finsupp/Single.lean:76,101` 给出 m()=1 和 support={()}。即使 ξ、H 同时为零而相位恒零，整数标签的支撑仍是这个单点。N02 公共生产者另允许 m=0，此时 a=1、κ=0；J6e 的匿名头没有 m 参数，也不把任意 ξ 的梯度结论扩展到空支撑。

未发现可由固定 API 或代数确定的错误。第 21 行阶数转换、第 31 行 CLM 外延化简、第 40–41 行在实际 fderiv 内消去单标签和以及第 46–52 行 CLM 改写仍由真实 Lean 验收。此次只作云侧静审，未运行 Lean，也未得到本候选的严格源码或公理输出。
