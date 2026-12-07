# R13/R14 → R11：同一物理场降宽与真实系数乘积

取 `g = J+1`，`X` 为实际材料坐标，`Ω` 为开集，`W ⊆ Ω` 为观测窗。一个支付发生项的实际慢系数为 `qₑ(x) = κₑ χₑ(x) πₑ(x) ρ(x)`，其中 `ρ` 是 R14 III 对同一原 pulse 的长度，`κₑ = -2 hₑ λₑ / ε²` 是有符号实常数。以下检查以现成接口为限，未运行 Lean。

## 原接口和正性

`CriticalEmbedding/Installation/Bridges.lean:24–26` 的 `WeightedJetBound k r U f B` 是 `0 ≤ B ∧ ∀ j ≤ k, ∀ x ∈ U, (r : ℝ)^j * ‖iteratedFDeriv ℝ j f x‖ ≤ B`。`CriticalEmbedding/Installation/NativeAccelerationJets.lean:27–28` 的 `JetBudget J r O S f K` 是 `ContDiffOn ℝ J f O ∧ WeightedJetBound J r S f K`。相同文件 `:30, :67, :73, :86` 的完整公共声明头如下。命名空间为 `CriticalEmbedding.Installation.NativeAccelerationJets`，继承的实例参数为 `{X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]`。

```lean
theorem JetBudget.le {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X} {f : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (h : a ≤ b) : JetBudget J r O S f b

theorem JetBudget.smul {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) {f : X → ℝ} {g : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (hg : JetBudget J r O S g b) :
    JetBudget J r O S (fun y => f y • g y) (2^J*a*b)

theorem JetBudget.add {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) {f g : X → G} {a b : ℝ}
    (hf : JetBudget J r O S f a) (hg : JetBudget J r O S g b) : JetBudget J r O S (f+g) (a+b)

theorem JetBudget.const_smul {J : ℕ} {r : {t : ℝ // 0<t}} {O S : Set X}
    (hO : IsOpen O) (hSO : S ⊆ O) (c : ℝ) {f : X → G} {a : ℝ}
    (hf : JetBudget J r O S f a) : JetBudget J r O S (c • f) (|c| * a)
```

在 `hχ : JetBudget g rχ Ω W χ Mχ`、`hπ : JetBudget g rπ Ω W π Mπ` 和 `hρ : JetBudget g rρ Ω W ρ Hρ` 内，三个价格分别由 `.2.1` 得到非负性，包括 `W = ∅`。乘法与 `const_smul` 已消费这些事实，没有另一个符号条件。若只给 `∀ x ∈ W` 下的导数不等式，需要调用者补真实非负预算；空窗时这类不等式对负价格也可真。`κₑ` 可为负或零。

## 同域降宽

`CriticalEmbedding/ThirdBatch07/MaskedFourModeSlowVelocity.lean:78–84` 的现有局部声明如下，其中 `D = EuclideanSpace ℝ (Fin n)`。

```lean
private theorem reduce_width {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j : ℕ} {a b : {w : ℝ // 0 < w}} {Ω W : Set D} {f : D → G} {P : ℝ}
    (hab : (a : ℝ) ≤ (b : ℝ)) (h : JetBudget j b Ω W f P) : JetBudget j a Ω W f P
```

同文件 `:140–145, :152–154` 取三种物理宽的二元 `min` 并逐项使用此声明。该私名用于文件内。任意范数空间 `X` 的下游消费只需保留原来的 `ContDiffOn` 和非负价格，逐阶用 `(a : ℝ)^j ≤ (b : ℝ)^j` 乘 `0 ≤ ‖iteratedFDeriv ℝ j f x‖` 后传递到旧界即可。`Mathlib/Algebra/Order/GroupWithZero/Basic.lean:513–514` 的 `pow_le_pow_left₀` 接受 `ha : 0 ≤ a`、`hab : a ≤ b`、任意自然数阶，无 `r ≤ 1` 条件。`JetBudget.le` 仅放大价格。`CriticalEmbedding/Installation/NativeCircleJets.lean:101–105` 的 `previous_width_positiveJets (J) (S) (f) (c) (s r) (hs : (s:ℝ) ≤ r) (R) (hR : 0 ≤ R)` 接受 `∀ j ≤ J, ∀ y ∈ S, (r:ℝ)^(j+1) * ‖iteratedFDeriv ℝ (j+1) f (c+(s:ℝ) • y)‖ ≤ R`，结论是另一坐标函数 `fun y => f (c+(s:ℝ) • y)` 的 `positiveJets J S ... (((s:ℝ)/(r:ℝ))*R)`，在 R11 的下一步才使用。

原树 `d168aac74c00c613596481203a011b8d9bff09c8` 的 1390 个 `CriticalEmbedding/**/*.lean` 源（排除 `verification/` 和 `Logs/`）均能与本地多份同 blob 源逐字核对，包括全部 201 个 Installation 源。87 个含 `JetBudget` 或 `WeightedJetBound` 全词；检查了直接以这两个原名出现的同域转换头，没有发现公开的同一 `f,O,S,K` 跨任意两个物理宽的直接接口。`Bridges`、`NativeAccelerationJets` 和 `NativeCircleJets` 的 Git blobs 分别为 `b167aff72aa62aafe6e96b0430229a7e6eaa5da5`、`ee71b7160c7c263dea1551c6d3897382b15b3701`、`a5f6a0d3ab6f72431a6dad76c1d236e79f57a836`。后续 R5 的 11267B 源与已归档 `CriticalEmbedding/ThirdBatch07/verification/pending-candidates-01/sources/MaskedFourModeSlowVelocity.lean.source.txt`、`verification/r4-producer-native-02/successor/MaskedFourModeSlowVelocity.lean.source.txt` 同为 Git `290ed4a61ae08468727ae8c1a85a2ee583e0019c`。所引 Mathlib pin 为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。

## 逐项的精确价格

固定一个发生项，`rₑ = min rχ (min rπ rρ) > 0`，三者都是真给定宽，无须索引非空前提。降宽后设 `E = (2 : ℝ)^g`，使用同一 `hΩ : IsOpen Ω` 与 `hW : W ⊆ Ω`。

1. `JetBudget.smul hΩ hW hπ hρ` 购买 `fun x => π x • ρ x`，价格 `E * Mπ * Hρ`。
2. `JetBudget.smul hΩ hW hχ ...` 购买 `fun x => χ x • (π x • ρ x)`，价格 `E * Mχ * (E * Mπ * Hρ)`。
3. `JetBudget.const_smul hΩ hW κₑ ...` 的场是函数空间中的 `κₑ • (fun x => χ x • (π x • ρ x))`，价格 `|κₑ| * (E * Mχ * (E * Mπ * Hρ))`。实标量作用逐点就是实数乘法，故场与 `qₑ` 逐点一致；整理指数与乘法得到 `|κₑ| * (2:ℝ)^(2*g) * Mχ * Mπ * Hρ`。每个非常数乘积付一次 `2^g`，常数作用只付 `|κₑ|`。若与单独定义的真实物理系数对接，仍须在 `Ω` 或所需邻域上识别其乘积表达式，才能传其导数。
4. 同一接收行、同一实正弦或余弦分量内先保留带符号的函数和，在共同物理宽上用 `JetBudget.add hΩ hW` 对实际发生项求和，价格上界为各项价格之和。空和对应零函数和零价格，`Mathlib/Analysis/Calculus/ContDiff/Basic.lean:77` 已给任意自然数阶 `iteratedFDeriv_fun_zero`。非负预算恒存；C 前值界仍取自 R13，后选的高阶价格用于 R11 的缩宽阈值。

## 跨发生项的共同宽及空族

对有限发生项集 `L`，非空时取 `r̄ = min' (L.image r)`，空时可取 `r̄ = 1`。`Mathlib/Data/Finset/Max.lean:130–149, :159` 的对偶声明给 `min'`、`min'_mem`、`min'_le`、`le_min'` 与 `lt_min'_iff`。非空时最小宽属于真实宽集合，因而正，同时每个 `rₑ` 都不少于它。若该组有共同 `δ > 0`，则对任意已给正 `s`，`s/rₑ ≤ δ` 对全组成立正好等价于 `s/r̄ ≤ δ`（非空时）。空组的分量是零，直接选 R11 的空索引，得到 `δ = 1`，没有宽比义务。若下游保留一个带零系数的形式行，需仍供该行的宽与宽比；可删掉该占位行或为它选取满足原宽比的宽。

若偏好统一取一次 `min'`，插入上界 `1 + ∑ e ∈ L, rₑ` 可使宽集合永远非空，而在任何非空组内都不改变真实最小宽。每个宽为正，故上界至少等于任一宽；空组时它是 1。直接插入 `1` 到物理宽集合，在所有真实宽都超过 1 时会引入额外约束。例如 `rₑ=3, s=1, δ=1/2` 原宽比满足而 `s/1` 超标。若最后还要同时选择 `s ≤ 1`，可在所有已乘好的容许上界 `δₐ r̄ₐ`、列宽的 `t rcolₐ` 的有限集合中插入 `1` 再取最小值。此时 `1` 是本来就有的最终尺度上界。各组的阈值不同则保留各自的 `δₐ r̄ₐ`；终端尺度只选择一次，在决定它的全部前置价格和正宽确定之后进行；这些价格须对仍待选择的终端尺度一致。
