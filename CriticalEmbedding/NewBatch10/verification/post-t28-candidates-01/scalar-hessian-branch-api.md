# 平面到直线的 Sard 标量基例：Hessian 非零的临界点

对开集 `U ⊆ E = Fin 2 → ℝ`，取 `P = Fin 1 → ℝ`、环境函数 `f : E → P` 及 `ContDiffOn ℝ ∞ f U`。设 `R` 是 `U` 内满足 `Df(x)=0` 且 `iteratedFDeriv ℝ 2 f x ≠ 0` 的点的任意子集。目标是实际参数空间上的 `volume (f '' R) = 0`。下面逐点造图、在图上使用已有等维测度定理，再以可数子覆盖合并。整条接线仅作静态审查。

## 从非零二阶微分取一条正则曲线

1. 固定 `x ∈ R`。由非零连续双线性微分的外延性，存在 `u,v : E` 使 `d = fderiv ℝ (fderiv ℝ f) x u v ≠ 0`。固定版本的 `iteratedFDeriv_two_apply` 按 `(m 0) (m 1)` 的次序求值。固定第二个向量，令 `h_v(y) = fderiv ℝ f y v : P`。由开集上的 `ContDiffOn.fderiv_of_isOpen` 及固定向量求值的连续线性性，`h_v` 在 `U` 上光滑。链式法则给出 `Dh_v(x)u=d`，而 `Df(x)=0` 给出 `h_v(x)=0`。这里使用了实际导数，所选的 `v` 在这一张图内固定。参见 Mathlib `Analysis/Calculus/ContDiff/FTaylorSeries.lean:949`、`ContDiff/Defs.lean:907`、`ContDiff/Comp.lean:500`。
2. `P` 只有一个坐标，故 `d 0 ≠ 0`。任给 `w : P`，`(w 0 / d 0) • u` 映到 `w`，于是 `Dh_v(x)` 满射，像的实维数为一。应用 `GlobalEmbedding.Paper.regular_level_local_graph_euclidean`，取源维二、靶维一。得到环境开集 `x ∈ V ⊆ U`、直线中的开集 `W ⊆ P`、环境函数 `g : P → E`，满足 `ContDiffOn ℝ ∞ g W` 以及 `g '' W = V ∩ h_v ⁻¹' {0}`。参数空间 `Fin (2-1) → ℝ` 正好是 `P`。上游实现用局部逆的目标域内切片来构造 `W`；调用处只需上述像等式。既不选反函数，也不需要 `g` 单射、`Dg` 满秩或 `g 0 = x`。参见 `GlobalEmbedding/Paper/RegularLevelLocalGraph.lean:27,116`，Git `47549bd8825463e0667aebfefadf76709de97932`。
3. 令 `q = f ∘ g : P → P`、`B = W ∩ g ⁻¹' R`。图像等式给 `g(W) ⊆ V ⊆ U`。对 `y ∈ R ∩ V`，由原条件 `Df(y)=0` 得 `h_v(y)=0`，所以它至少有一个属于 `W` 的原像，该原像自动属于 `B`。反向直接由 `B` 的定义和图像等式得到。故 `f '' (R ∩ V) = q '' B`。这个步骤使用每个被覆盖点自己的临界条件。若将 `B` 换成全部 `W`，结论可能失效：实坐标例 `f(s,t)=s²+t³` 在原点临界且 Hessian 非零；取第一坐标方向，则 `h_v=2s`，沿其整条零水平线的值为 `t³`，每个原点邻域都得到非零长度的像。非零 Hessian 在此使 `h_v` 正则，原函数在中心仍然临界。

## 在直线上使用实际等维临界像定理

4. 对 `t ∈ B`，`W` 开且 `t ∈ W`，故可从 `ContDiffOn` 提取 `g` 在 `t` 的环境导数。类似地由 `g t ∈ R ⊆ U` 得 `f` 在 `g t` 可微，实际导数为零。相复合给 `HasFDerivAt q 0 t`，再限制得到 `HasFDerivWithinAt q 0 B t`。这里选择的导数族为常值零连续线性映射 `P →L[ℝ] P`。一维零映射行列式为零，可由 `LinearMap.det_zero` 和 `Module.finrank_fin_fun` 化简。对 `volume : Measure P`、集合 `B`、这个指定的导数族直接使用 `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` 得 `volume (q '' B)=0`。它接受任意集合上的指定导数，免去了证明导数在 `B` 上唯一，也免去了 `MeasurableSet B`。参见 Mathlib `MeasureTheory/Function/Jacobian.lean:645`，Git `31b6014f2af1bf819e84799e91261cccbc9ef01c`，及 `LinearAlgebra/Determinant.lean:271`。
5. 对每个 `x ∈ R` 以相应的 `V` 提交 `volume (f '' (R ∩ V))=0`。直接应用 `GlobalEmbedding.Paper.avoidance_image_null_of_locally_null`。它在第二可数的源空间中选可数开子覆盖并以可数并的零测性收尾，允许各图的 `v,V,W,g` 各异。无需预选同一 Hessian 方向，亦无需 `R` 或 `f '' R` 可测。参见 `GlobalEmbedding/Paper/AvoidanceCountableLocalNull.lean:21`，Git `291e193832e830dfc57b9943dcad15858c0ea080`。

## 已验 T26 可直接消费未选坐标的核直线

若从 `regular_level_local_graph` 的一般版本出发，图参数是实际核 `K = ker Dh_v(x)`，`dim K + 1 = 2`。保留这条核直线，令 `q = f ∘ g : K → P`。在真实开集 `S = (univ : Set P) ×ˢ W` 上取 `H(a,t)=q(t)-a`。由 `g(W)⊆U` 得 `q` 在 `W` 上光滑，故 `H` 在 `S` 上联合光滑。任给 `w:P`，方向 `(-w,0)` 在每个点映到 `w`，所以总导数满射，特别满足 T26 在坏零点的假设。取参数维一、材料空间 `K`、靶空间 `P`，在 T26 中使用 `dim K=dim P`。其结论给几乎处处的 `a`，每个 `t∈W` 若 `q(t)=a`，则该点固定 `a` 的材料导数 `D(q(·)-a)(t)=Dq(t)` 满射。在 `B = W ∩ g ⁻¹' R` 上实际 `Dq(t)=0`，不可能打到 `P` 的常值一向量。因此上述每个好 `a` 都不在 `q '' B`，由 `measure_eq_zero_iff_ae_notMem` 得同一零测结论。图的材料域只取 `W`；这里使用全参数域是平移族特有的自由选择。全程不需要对 `K` 搬运 Haar 测度。直接版第 4 步和本段是两条可择一的接线。

T26 的已验公名为 `CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq`。其实际源码 `CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean:10,32,108`，Git `332fd9c63ab975698d2d7d51e5ce4acf5c773a8c`，从正则水平图与等维 Jacobian 定理证明，并未调用本标量分支，因而这次复用没有循环。

## 使用边界与待接之处

- 正则图和 Fréchet 导数接口的输入是定义在环境向量空间上的函数。只要求 `f` 在开 `U` 上、`g` 在开 `W` 上光滑；这些集以外的取值不参与。若来源给的是开子集上的内在函数，须先给当地的环境表示和相等的芽，再在开邻域内传真实导数，不需全局光滑延拓。以上统一使用 `Fin 1 → ℝ`。换成 Lean 的 `ℝ` 时要显式处理类型和测度，例如在线坐标转换中用 `MeasureTheory.volume_preserving_funUnique`（`MeasureTheory/Constructions/Pi.lean:846`）。
- 锁定的正则图接口要求 `h_v` 在开集上 `C∞`。论文所用的光滑情形满足；若意图给出最优的原函数 `C²` 版本，仅能直接推出 `h_v` 为 `C¹`，还需与这一正则度匹配的图定理。标量 Hessian 也消失的部分要另行处理。已登记 T29 处理平坦导数集；本接线未实现或编译。对更高靶维的正秩分支仍需切片秩比较和适当的 Fubini 步骤。
- 原稿 TeX 第 100–107、122–124 行需要实际法截面及相对端点同伦。Reference 原认领 Issue #1 评论 `7415607827` 和 B01 的 `reference-zero-set-review-04/HANDOFF.md` 保持既有范围。T29 已登记计划第 72–74 行将本标量非平坦分支和几何族均列在其本次实现范围以外。本记录给出局部数学与 API 接线，未新增认领、公名或原生命令。
