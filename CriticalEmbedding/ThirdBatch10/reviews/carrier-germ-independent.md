# 真实载波在共同观察图上的局部一致性

对固定论文第 2803–2807、2896–2909、2931–2934、3132–3136 行，实际观察点 x 附近的同一载波函数足以传递归一化微分和任意指定有限阶的导数。把两个实际标量代表都写成同一观察模型上的函数 a,b:E→ℂ。E 是实赋范空间。固定同一个 w，定义 K(a)(y)=(−iw·a(y)⁻¹)•Dℝa(y)。固定 mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 已有完整的局部一致性接口。

| 既有接口 | 对实际载波的用法 |
| --- | --- |
| `Set.EqOn.eventuallyEq_of_mem`，Order/Filter/Basic.lean 第 1378 行 | 给定 `EqOn a b U` 和 `U ∈ 𝓝 x`，得到 `h : a =ᶠ[𝓝 x] b`。可用 `IsOpen.mem_nhds` 由开放 U 及 x∈U 支付后一项。一般条件等价于 x∈interior U。 |
| `Filter.EventuallyEq.fderiv`，Analysis/Calculus/FDeriv/Congr.lean 第 261 行 | 从 h 得到整个导数场的邻域等式 `fderiv ℝ a =ᶠ[𝓝 x] fderiv ℝ b`。基域参数隐式，可写 `h.fderiv (𝕜 := ℝ)`，或由期望类型指定。相邻第 258 行的 `fderiv_eq` 只给 x 处的值。 |
| `Filter.EventuallyEq.fun_comp` 和 `Filter.EventuallyEq.smul`，Order/Filter/Basic.lean 第 1028、1064 行 | 在 h 两边施以同一函数 z↦−iw·z⁻¹，得到系数的邻域等式。与导数场的邻域等式逐点数乘，得 `hK : K(a) =ᶠ[𝓝 x] K(b)`。 |
| `Filter.EventuallyEq.iteratedFDeriv`，Analysis/Calculus/ContDiff/FTaylorSeries.lean 第 886 行 | 这里基域是显式参数。`hK.iteratedFDeriv ℝ k` 给两个 k 阶导数场在邻域内相等。`.eq_of_nhds` 给 x 处的实际多重线性映射相等，故其范数也相等。 |

这些运算是等式传递，适用于 k=0，且没有额外可微性要求。复数求逆在 Lean 中全定义，两个相等的值求逆后仍相等。真实单位载波 a 的非零性在导出其微分公式时由复指数提供。若已知 b 取得 N02 或 J6c 要求的相位正则性和导数价格，就可把所得同点界沿上述等式传递给 a。需要显式可微性时，`Filter.EventuallyEq.differentiableAt_iff` 也可沿同一邻域等式使用。

每个标签的完整实相位和波长只须在相应观测点的共同邻域产生同一个原始载波。有限个叶的邻域可取有限交，再逐项作整数幂和有限乘积。某个被消去的祖先仍由真实树规定其包络及作用域。载波的一致性只传递载波的导数。不同观察图的标量拉回须先放在同一材料坐标，然后才能使用表中的一致性。若要在两张图之间变换余切值，对在 y 可微的换图 χ 及在 χ(y) 可微的标量 a，链式法则给 K(a∘χ)(y)=K(a)(χ(y))∘Dχ(y)。进一步求导保留 D²χ 等过渡项以及完整 chirp。对相位梯度在两点之间的量化移动，仍需沿路径的 Hessian 界。

给定集合 S 及 x∈S，EqOn 一般只给相对 S 的一致性。作逻辑检验，取薄比较集合 S={0}、w=1，令 a(t)=exp(i t^(k+1))、b(t)=1。两个单位载波在整条实线上都非零。S 仅用来比较它们在一点的取值，此例未指定任何强迫张量或其支撑。两函数在 S 上相等，按实切向量的标准坐标则有 K(a)(t)=(k+1)tᵏ dt，K(b)=0，所以两个余切场在 0 的 k 阶导数相差 (k+1)!。闭支撑位于一个开放且相位一致的缓冲区内时，每个支撑点都有所需的真实邻域，无需统一的邻域半径。以上是固定接口的静态审查，没有新增 Lean 定理或原生回执。
