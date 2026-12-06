# 原始叶乘积的匿名四倍界

`CriticalEmbedding.ThirdBatch10.IntegerCarrierTreeCheck` 拟包含 `carrier-tree-interface.lean.txt` 中的一个匿名 `example`。它给出原始乘积在 x 的真实归一化余切场的 k 阶导数界。起点是每次出现的有符号系数 `p : Occ →₀ ℤ`、标签函数和真实相位，预算也对全部原始出现计数。不同出现可落在同一物理标签，相同的标签在公式中使用同一个 `φ l` 和 `wavelength l`。`let m := p.mapDomain label` 固定净重数，所有正波长和正则性假设仅施于 `m.support`。此阶段存放无证明体接口与依赖图。

| 步骤 | 依赖 | 所需等式或界 |
| --- | --- | --- |
| 1. 按标签合并原始载频 | `Finsupp.prod_mapDomain_index`、`zpow_zero`、`zpow_add₀`、`Complex.exp_ne_zero` | 固定 y，给每个标签取 `h l z=(exp(i φ_l(y)/w_l))^z`。按标签取净重数后的 `m.prod h` 精确等于 `p.prod (fun i z => h (label i) z)`。对 y 作函数外延，获得整个原始乘积函数的等式。 |
| 2. 读成公共定理使用的指数 | 步骤 1、`Complex.exp_int_mul`、`Complex.exp_sum` | 将同一净乘积写成一次纯虚指数，其实相位为 `∑ l ∈ m.support, (m l : ℝ) * φ l y / wavelength l`。全函数等式可同时改写 `a y` 和 `fderiv ℝ a y`，且对它们的组合仍能取真高阶导。 |
| 3. 收缩原始出现预算 | `Finsupp.sum_mapDomain_index`、`Int.cast_add`、`Finset.sum_le_sum`、`le_abs_self`、`neg_le_abs` | 对给定的净重数固定 `σ l = if 0 ≤ (m l : ℝ) then 1 else -1`。以关于整数 n 的加性函数 `h l n = σ l * (n : ℝ)` 代入 `sum_mapDomain_index`，左边恰是 `∑ l ∈ m.support, |(m l : ℝ)|`，右边是 `∑ i ∈ p.support, σ (label i) * (p i : ℝ)`。右边逐项至多 `|(p i : ℝ)|`，再用给定原预算。 |
| 4. 作用于实际求导的原始乘积 | 步骤 2、步骤 3、`CriticalEmbedding.ThirdBatch10.normalized_carrier_fderiv_and_jet_bound` | 在净重数 m 上调用公共定理，对每个存活 l 用 `0 < w ≤ wavelength l` 得 `0 < w / wavelength l ≤ 1`。真实第 k+1 阶相位界 H 将细加权和控制在 `H * ∑ |m l|` 内，得到目标 `4 * H`。 |

步骤 1 和 3 独立；步骤 2 依赖 1，步骤 4 同时依赖 2 和 3。完整物理标签由原 #8 识别，含完整实二次 chirp 的同一标量经所用观察图拉回后才赋给 `φ l`。即使某一完全抵消的标签没有任何局部光滑性，其出现也先在整个载频函数中精确消去，随后才取真实导数。Lean 的实数全除法使头中的原乘积对全部波长取值有定义；论文里的物理波长本身为正。空净支撑得到常值 1。取消叶仍对原始预算有贡献，祖先的包络和守卫由实际树保留。B03 关于 μ₅/μ₃ 的中性平均仍在原 Q04 范围。

唯一 import 为 `CriticalEmbedding.ThirdBatch10.IntegerCarrierJets`，使用 `open scoped BigOperators`，匿名例置于 `CriticalEmbedding.ThirdBatch10`。已静态沿当前生产者的三个 public import 和固定 Mathlib 的 public import 递归核对，`Mathlib.Data.Finsupp.Basic`、`Mathlib.Algebra.BigOperators.Finsupp.Basic`、`Mathlib.Algebra.Order.BigOperators.Group.Finset` 和复指数有限和接口均可见。此检查直接调用公共 N02。两条已冻结的匿名检查继续独立存在，不引入辅助公名。固定论文对应 2801–2807、2832–2844、2896–2909、2931–2934、3132–3136 行。原 #8 继续负责实际抽样、图册和标签、相位导数表、符号及守卫；本接口不增加任何几何或正则性前提给被抵消标签。
