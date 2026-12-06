# K3 单支撑核维数接口审查

截至本地检查，`repo/CriticalEmbedding` 下的 1,561 份 Lean 源文件中没有从 `UniqueShortNull P d` 和 `S.card ≤ d` 推出 `Module.finrank ℝ (Funded.supportedFirstKernel P (S : Set ι)) ≤ 1` 的现成声明。原 #3 的 `proportional_of_supported_kernel_union` 方向相反。本窗 K1 则从对应列子表的真实秩界开始。原 #3 已公布的 `exists_short_factor_of_null` 可直接消费此处的局部维数。上次缓存的原 #3 续批公告 7424030283 及交叉复核 7452159964 已标明短因子及共享因子的既有所有权。在正式登记前，主协调者仍需核对最新 claim。

Mathlib `LinearAlgebra/Dimension/FreeAndStrongRankCondition.lean:193` 提供

```lean
theorem finrank_le_one_iff [Module.Free K V] [Module.Finite K V] :
    finrank K V ≤ 1 ↔ ∃ v : V, ∀ w : V, ∃ c : K, c • v = w
```

令 V 为实际支撑核。固定 v∈V，其非零坐标的有限集包含在 S 内，因为 v 在 S 外恒零。`Finset.card_le_card`、`hS`、`v.property.1` 把每个非零 v 精确转为原 `IsShortNull P d`。若 V 全零，取零生成元。否则固定非零 u∈V，对零 v 取系数零，对非零 v 使用 `huniq`，再用 `Subtype.ext` 把向量等式提升回 V。这样可在匿名消费者中直接填 `exists_short_factor_of_null` 的最后一个维数前提。若需要在多个实际调用处重复此转换，K3 的公用接口才省去重复。这里未编写规范证明或认领公名。

该断言逐个 S 成立，不能将任意两个各有 d 个元素的集合的并当作一个合格 S。即使有非零锚、且 `4*d < n+4` 成立也可能失败。取 d=3, n=9；把列 `0,e₁,e₂,e₃,e₁+e₂+e₃` 放在前三个坐标，其余六个坐标填零。任何至多三列的非零关系都只能支持在零列。两个三元素集合 `{0,1,2}` 与 `{0,3,4}` 的并容纳两个独立核方向。原 `exists_shared_factor_for_null_family` 对并的维数前提，须来自先前的 `2*d` 子表真实秩界。若只有 `huniq`，可逐矩阵产出各自短因子，再直接比较两个短因子。
