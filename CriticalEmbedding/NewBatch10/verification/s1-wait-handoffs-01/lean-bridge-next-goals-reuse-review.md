# 余一维 Sard 接线的独立源码复核

**结论：源码接线通过。** 核对对象为同目录 `lean-bridge-next-goals.md`，9811 字节，Git `96b79c4ede826d87857de52af0b5c99de479b984`，SHA-256 `f003f3da80a09ecc41a5be1ea0ef4a7a679316f6248318fb7c6ea6bc6d1ee85b`。保留原稿及当前冻结输入。以下判断是证明路线的静态检查；完整归纳及参数版本仍待原负责人装配。

## T26 的平移与模型类型

取报告第 16 行的 `q = f ∘ g : K → P 1`、开集 `W ⊆ K` 及 `B = W ∩ g ⁻¹' R`。由实际等式 `g '' W = V ∩ h ⁻¹' {0}`，可得 `MapsTo g W U`，故 `q` 在整个 `W` 上光滑。对 `t ∈ B`，以 `g t ∈ R` 给出的原导数为零，在两个开域内取实际导数并用链式法则，得 `Dq(t)=0`。既不需要 `g` 单射，也不要求 `R` 可测。[上游图合同，27–40](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/RegularLevelLocalGraph.lean#L27)

对 `H(a,t)=q(t)−a`，T26 取 `p=1`、`X=K`、`F=P 1`、`S=univ ×ˢ W`。联合导数送 `(−w,0)` 到 `w`，实际材料导数为 `Dq(t)`。每个 T26 给出的好参数 `a` 若属于 `q '' B`，则存在 `t ∈ B` 且 `H(a,t)=0`；由好参数条件 `Dq(t)` 满射，但它是零且 `P 1` 非平凡。因此输出的 AE 谓词蕴含 `a ∉ q '' B`。用 `measure_eq_zero_iff_ae_notMem.mpr` 便得像零测。图给的是 `finrank ℝ K = finrank ℝ (P 1)`，T26 在其两个不同的类型上可直接应用，整个过程只用目标体积。若改走 Jacobian 的行列式定理，须先通过 `e : P 1 ≃L[ℝ] K` 转为同类型端映射，并在 `e ⁻¹' B` 指定其实际零导数的 within 限制。两个等维空间无法仅靠维数等式在 Lean 中互换。[T26 公头](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/1386d056809d1f390d24b2d00ac59dae75a11b69/CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean#L10) · [AE 等价](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/OuterMeasure/AE.lean#L145) · [Jacobian 接口](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/Jacobian.lean#L645)

## 切片与乘积体积

正秩处只要求一个输出分量的导数非零。隐函数图缩到**整个**正反光滑的开域后，在 `O=e.target` 上有实际等式 `G(t,z)=(t,H(t,z))`。对每个 `w=(t,z)∈O`，记 `B(w)=D(H(t,·))(z)`；联合空间导数沿 `inr` 的限制等于这个切片导数。由 `DG(w)(a,v)=(a,A(w)a+B(w)v)`，取目标 `(0,b)` 给必要性，任意目标 `(a,b)` 时解 `B(w)v=b−A(w)a` 给充分性。固定 `t` 的归纳调用在开切片 `Oₜ` 上，源 `K` 维数为 `d+1`、靶 `P d` 维数为 `d`，包含空切片。实有限维保证所需完备性及局部紧性。[实际图及缩域](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/IncrementsLocalAdaptedPhaseCoordinates.lean#L99) · [实际材料切片](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/IncrementsJointSpatialJets.lean#L31)

第 27 行的 `M=G '' C₀` 给出了 Fubini 所需的可测对象。选小紧球 `C ⊆ O`；`B` 在该球上连续，临界条件是最大秩开条件的补集，在紧子类型上闭。由此 `C₀` 紧，`M` 是分裂靶的紧 Borel 集。每个 `(t,b)∈M` 的源见证首坐标必为 `t`，故截面包含于归纳给出的同一 `H(t,·)` 的临界值像；逐个 `t` 的零测便给出所需 AE 等式。`MeasureTheory.Measure.measure_prod_null_of_ae_null` 两项输入恰为 `MeasurableSet M` 和 `(fun t => ν (Prod.mk t ⁻¹' M)) =ᵐ[μ] 0`；该方向源代码明确省略 `[SFinite ν]`。输出是 `μ.prod ν M=0`。随后 `volume_preserving_piFinSuccAbove` 的各坐标 SigmaFinite 假设由实数体积满足，以同一 `i` 沿 `σᵢ : P (d+1) → ℝ × P d` 取零集原像即可。任意指定子集 `R` 只用于集合包含和外测度单调性，无须证明其投影可测。[秩开性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/FiniteDimension.lean#L331) · [乘积零测的确切前提](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Prod.lean#L381) · [体积拆分方向](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Constructions/Pi.lean#L809)

一般参数应用须另在每个**移动的坏零点**用总导数满射，并借图上函数局部恒零得到 `DF ∘ Dg = 0`。若投影导数满射，从总导数某个原像减去同首分量的图切向量，即保留所需像且首分量为零，和材料导数非满矛盾。此处核维为 `p+1`，需待普通余一维 Sard 在该源模型上成立；此前标量段的 T26 平移只用了等维。报告正确地区分了两种参数消去。原始族、共同参数和端区仍由原几何负责人交付。[已实现的逐点消去](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/1386d056809d1f390d24b2d00ac59dae75a11b69/CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean#L67)

## T29 登记的归属边界

从保存的 Issue #1 完整正文逐条复核，四条记录的作用不同。

| 记录 | 原文字段 | 归属判断 |
| --- | --- | --- |
| [7464026573：登记](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464026573) | “唯一新公名CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero”；“正秩Sard归纳及非零Hessian曲线分支均保留各原owner” | 明文将两个分支排除在本窗 T29 的实施范围外。 |
| [7464091153：第一阶段发表](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464091153) | “其余Sard分支/原Reference实际几何不计闭合。” | 本窗实际生产合同只覆盖平坦部分，在严格维数不等式下调用。 |
| [7464428601：续租](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464428601) | “原Reference几何、正秩Sard及非零Hessian分支继续只做复用/API分析” | 续租维持源码复用审查边界。 |
| [7464606231：候选快照](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7464606231) | “原Reference实际法截面/相对同伦、完整正秩Sard和各原owner归属不变，零新增认领。” | 标量 Hessian 说明属于交接，未将该分支移交本窗。 |

这四条明确了本窗边界，未分别指定两个一般分析分支各自的具名负责人。原 Reference 的具体相对族保留原登记。没有新增公开声明、认领或原生执行。
