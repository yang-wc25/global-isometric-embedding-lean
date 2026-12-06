# 原始叶乘积如何进入净整数载频

固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 已有将叶乘积按标签合并的完整恒等式。净重数的绝对值总和由有限和三角不等式及按标签分组的恒等式控制。原 #8 可直接使用这些声明给整数载频接口提供输入。

设 `S : Finset Occ` 枚举各次叶出现，`tag : Occ → Label` 标出物理标签，`n : Occ → ℤ` 给出每次的有符号重数。取 `m = ∑ i ∈ S, Finsupp.single (tag i) (n i)`。不同出现可有相同的 `tag`；若树编码为一个列表，可用其出现位置作为 `Occ`，从而保留重复叶。在一个共同观察域的固定点 x，写 `u l = exp(i φ_l(x)/w_l)`，其中每个 `φ_l` 都是带实二次 chirp 的同一个固定标量经实际观察图拉回所得。

## 乘积的精确复用

| 接口 | 实际取值与结论 |
| --- | --- |
| `Finsupp.prod_finsetSum_index`，`Mathlib/Algebra/BigOperators/Finsupp/Basic.lean` 第 492 行 | 取 `g i = Finsupp.single (tag i) (n i)` 与 `h l z = (u l)^z`。定理的方向是 `∏ i ∈ S, (g i).prod h = (∑ i ∈ S, g i).prod h`。 |
| `Finsupp.prod_single_index`，同文件第 67 行 | 每个原叶的 `(g i).prod h` 等于 `(u (tag i))^(n i)`。`h l 0=1` 由 `zpow_zero` 给出。`h l (a+b)=h l a*h l b` 使用 `zpow_add₀ (Complex.exp_ne_zero _) a b`，包括重数相反而其和为零的情形。 |
| `Finsupp.prod_mapDomain_index`，`Mathlib/Data/Finsupp/Basic.lean` 第 409 行 | 若原叶已为 `p : Occ →₀ ℤ`，直接取 `m=p.mapDomain tag`，该定理给 `m.prod h = p.prod (fun i z => h (tag i) z)`。`Finsupp.mapDomain_apply` 第 269 行按相同标签加和，`Finsupp.mapDomain_support` 第 371 行给 `m.support ⊆ p.support.image tag`；反号可使包含关系严格。 |
| `Finsupp.prod_add_index'`、`Finsupp.prod_neg_index`、`Finsupp.prod_zero_index`，`Algebra/BigOperators/Finsupp/Basic.lean` 第 363、265、86 行 | 若已有递归的整数标签树，可分别对乘法节点、取负节点和零净标签求值。对真实纯相位标签，`Complex.norm_exp_I_mul_ofReal` 与 `Complex.inv_eq_conj` 将物理复共轭识别为逆元。 |

在每个实际观察点取上述等式后，对观察点作函数外延便得到同一函数的恒等式。净乘积的展开就是 `∏ l ∈ m.support, (u l)^(m l)`，接续 N02 的整数幂乘积匿名消费。若输入是任意复标量而非复指数，要给每个参与合并的标量无零性，或直接在其单位群中计算。在复数零处，正负整数幂的消去并不满足 `zpow_add₀` 的前提。对本论文的真实复指数，`Complex.exp_ne_zero` 对任意标签成立。

## 净重数的总量

令 `S_l=S.filter (fun i => tag i = l)`。`Finsupp.finsetSum_apply`（`Algebra/BigOperators/Finsupp/Basic.lean` 第 269 行）及 `Finsupp.single_apply`（`Data/Finsupp/Single.lean` 第 57 行）给出 `m l=∑ i ∈ S_l, n i`。在每个纤维应用 `Finset.abs_sum_le_sum_abs`（`Mathlib/Algebra/Order/BigOperators/Group/Finset.lean` 第 371 行），然后在 `l∈m.support` 上求和，得到

\[
\sum_{l\in\mathrm{supp}(m)}|m_l|
\le \sum_{l\in\mathrm{supp}(m)}\sum_{i\in S_l}|n_i|
=\sum_{i\in S,\;\mathrm{tag}(i)\in\mathrm{supp}(m)}|n_i|
\le\sum_{i\in S}|n_i|.
\]

等式使用 `Finset.sum_fiberwise_eq_sum_filter S m.support tag (fun i => |n i|)`；它由 `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` 第 248 行的乘法式经 `to_additive` 声明。末步使用 `Finset.sum_le_sum_of_subset_of_nonneg`，因每个叶的绝对值非负。若用 `S.image tag` 枚举所有纤维，则可改用 `Finset.sum_fiberwise_of_maps_to`（同文件第 264 行的加法版本）。此处绝对值满足次可加性；把 `abs` 作为 `Finsupp.sum_add_index'` 的加性函数会给出错误的等式。

N02 的目标使用实数绝对值。可先以 `Int.cast_sum` 在实数上对纤维和取绝对值，再用上述 `Finset.abs_sum_le_sum_abs`；若从整数绝对值不等式送入实数，则使用 `Int.cast_abs` 与 `Int.cast_sum`。以自然数计数的版本有 `Int.natAbs_sum_le`（`Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` 第 1165 行）。因此四个重数为 ±1 的原始叶给实数净总量至多 4；对一般整数重数，界是原始 `∑|n_i|`，须由实际树预算给出它至多 4。

固定论文 2801–2807、2832–2844、2896–2909、3132–3136 将这一步用于同一站点、图、窗、宽度和 cubature stratum 的完整物理标量。各出现的 `tag` 相等时，带 chirp 的整相位和波长必须一致。一个标签在 `m.support` 中消失只说明其空间相位因子精确抵消，它的祖先包络、守卫和支撑仍按实际树保留。最快波长只比较存活标签。B03 两份归档已经说明 μ₅/μ₃ 能提取中性项，且细标签的 +2 与 −1 在 μ₃ 上相同。以上合并与预算始终使用整数，须保留这个区别。原 Correction 蓝图 Q02.04、Q03.01、Q04.01 继续负责将代数恒等式用于同一真实树、载频、符号和样本。此核对只使用本地冻结源码及已读归档。
