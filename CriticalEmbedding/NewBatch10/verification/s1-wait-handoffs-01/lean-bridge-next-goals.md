# 余一维 Sard 的剩余 Lean 接口

**目标及状态。** 记 `P m := Fin m → ℝ`（下文书写约定）。对有限维实赋范空间 `E`、`finrank ℝ E = m+1`、开集 `U : Set E` 和 `hf : ContDiffOn ℝ ∞ f U`，目标是

```lean
MeasureTheory.volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0
```

这里 `f : E → P m` 定义在环境空间，体积只出现在目标。证明此全临界集的命题后，任意子集的版本直接由 `measure_mono_null` 得到。归纳项以 **m 为索引，量化源模型 E、开域 U、函数 f**，允许用依赖当前中心的核空间实例化。以下是待装配的局部目标，不是新的公名、认领或编译记录。T26 有实际验收；T29 是候选，以下两次调用以它通过自己的验收为前提。依据 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`、GlobalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 和本窗留存源码。

## 1　标量基例的非平坦部分

**局部合同。** `dim E = 2`，`f : E → P 1` 在开 `U` 上光滑。给任意 `R ⊆ {y | y ∈ U ∧ Df(y)=0 ∧ iteratedFDeriv ℝ 2 f y ≠ 0}` 及 `x∈R`，要交付 `∃ V, IsOpen V ∧ x∈V ∧ volume (f '' (R∩V))=0`。不需 `R` 可测。

* 由 `iteratedFDeriv_two_apply`（Mathlib `Analysis/Calculus/ContDiff/FTaylorSeries.lean:949`）及非零二阶微分，取 `u,v` 使 `D(Df)(x) u v ≠ 0`。在这张图内固定 `v`，取实际函数 `h(y)=Df(y)v : P 1`。`ContDiffOn.fderiv_of_isOpen`（`ContDiff/Defs.lean:907`）与固定向量处的连续线性求值给出光滑性，链式法则给 `Dh(x)u ≠ 0`。一维靶保证 `Dh(x)` 满射，且 `h(x)=0`。
* `GlobalEmbedding.Paper.regular_level_local_graph`（`Paper/RegularLevelLocalGraph.lean:27–40`）给 `K=ker Dh(x)`、`dim K+1=2`、开 `x∈V⊆U`、开 `W⊆K` 和 `g : K → E`，满足 `g '' W = V ∩ h ⁻¹' {0}`、`ContDiffOn ℝ ∞ g W`。取 `B=W∩g⁻¹'R`，`q=f∘g`。每个 `y∈R∩V` 有 `h(y)=0`，从图像等式取一个 `t∈B` 即覆盖；每个这样的 `t` 则有 `Dq(t)=0`。图像等式足够，中心原像不必为零。若把 `B` 换作整条曲线，断言即可能为假，如 `f(s,t)=s²+t³` 在 `s=0` 上取一段区间的值。
* **核模型的短接线。** 对 `H(a,t)=q(t)−a` 在 `(univ : Set (P 1)) ×ˢ W` 上用 `CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq`（`EqualDimRegularZeros.lean:10–22`）。`dim K = dim (P 1)` 正是其维数前提；总导数沿 `(−w,0)` 取到任意 `w`，材料导数为 `Dq(t)`。因此每个好 `a` 避开 `q '' B`，由 `measure_eq_zero_iff_ae_notMem` 得所需零测。这里没有为 `K` 选源测度。另一条路线是先用 `ContinuousLinearEquiv.ofFinrankEq`（`Topology/Algebra/Module/FiniteDimension.lean:426`）取 `e : P 1 ≃L[ℝ] K`，在 `e⁻¹'B` 上对端映射 `q∘e : P 1 → P 1` 使用 `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`（`MeasureTheory/Function/Jacobian.lean:645`），给定的 within 导数族取零。仅有维数相等不能把不同类型的 `q : K → P 1` 直接传入行列式接口。

**其余基例。** `m=0` 时所有导数均满射，坏集为空；单点目标的体积不参与。标量靶时，非满射等价于零导数。余下 `Df=D²f=0` 用 T29 的 `volume_image_eq_zero_of_iteratedFDeriv_eq_zero` 取 `k=2`，维数门为 `2<3`；`m≥2` 的零微分部分取 `k=1`，维数门为 `m+1<2m`。`norm_iteratedFDeriv_one`（`FTaylorSeries.lean:944`）将 `Df=0` 接到一阶迭代导数；`hf.contDiffAt (hU.mem_nhds hx)` 后降低阶数即供给局部正则性。T29 两匿名例使用全域函数，公头允许逐点条件，故开域版本可直接用公头。

## 2　正秩分片与可测集

**归纳接口。** 写 `m=d+1`，则 `dim E=d+2`。给任意位于开域内的正秩坏集 `R` 及 `x₀∈R`，目标仍是上述局部零测结论。唯一归纳输入为对任意 `dim K=d+1`、开 `V⊆K`、光滑 `h : K → P d` 的**全部非满射点**像零测。可以将余下工作拆为下面三段；中间两段可作同一局部证明的 `have`。

1. **同一输出坐标下的局部式。** 取使 `ℓ=D(y↦f(y)i)(x₀) ≠ 0` 的实际坐标 `i : Fin (d+1)`。`fderiv_apply`（`Analysis/Calculus/FDeriv/Prod.lean:490`）给投影公式。置 `K=ker ℓ`，用 `LinearMap.finrank_range_add_finrank_ker` 得 `dim K=d+1`。需要一个 `e : OpenPartialHomeomorph E (ℝ × K)`，`x₀∈e.source⊆U`，正反在各自开域光滑，且 `(e y).1=f(y)i`。Mathlib `HasStrictFDerivAt.implicitToOpenPartialHomeomorph`、`.implicitToOpenPartialHomeomorph_fst`、`.mem_implicitToOpenPartialHomeomorph_source`（`Analysis/Calculus/Implicit.lean:458,471,488`）给原图；应按 GlobalEmbedding `Paper/IncrementsLocalAdaptedPhaseCoordinates.lean:99–131` 限制到图导数可逆的开邻域，并用 `OpenPartialHomeomorph.contDiffAt_symm`（`ContDiff/Operations.lean:888`）得到整个靶开域上的逆光滑。若直接用现成 `increments_exists_local_adapted_phase_coordinates`（同上游文件第 51 行），须先把 `E` 换到其字面 `EuclideanSpace ℝ (Fin (d+2))`，加零维参数项并拆坐标。单个非零分量仅是构图条件，未假设常秩邻域。
2. **实际导数的双向比较。** 令 `O=e.target`、`σᵢ(v)=(v i, fun j ↦ v (i.succAbove j))`，`H(t,z)j=f(e.symm(t,z))(i.succAbove j)`，`G(t,z)=(t,H(t,z))`。在同一开域 `O`，`G=σᵢ∘f∘e.symm`；两条局部逆恒等式给外侧坐标导数可逆。需要的实际等价是：每个 `w=(t,z)∈O`，`Surjective Df(e.symm w) ↔ Surjective D(H(t,·))(z)`。`GlobalEmbedding.Paper.incrementsJointSpatialJets_bridge`（`Paper/IncrementsJointSpatialJets.lean:31–44`）给 `B(w)=D(H(t,·))(z)=DH(w)∘inr` 和 `B` 的联合光滑性。`DifferentiableAt.fderiv_prodMk`（`FDeriv/Prod.lean:103`）给 `DG(w)(a,v)=(a,Aa+Bv)`，其中 `A=DH(w)∘inl`。取目标 `(0,b)` 得必要性；解 `Bv=b−Aa` 得充分性。每个 `Oₜ=(Prod.mk t)⁻¹'O` 是开集；`H(t,·)` 是其上的实际光滑切片。`H=0` 的例子说明即使完整导数有正秩，切片导数仍可为零。这个等价与低维实例化是待写的适配。
3. **紧像的 Fubini 接口。** 取中心在 `e x₀` 且 `C=closedBall (e x₀) ε⊆O`，`ε>0`。置 `C₀={w∈C | ¬Surjective (B w)}`，`M=G '' C₀`。对原始集合 `s` 任意的情形，切勿将 `C₀` 换作 `C∩e''s` 并声称其紧。在紧子类型 `C` 中，`B` 连续，满射是最大秩开条件（`isOpen_setOfPred_nat_le_rank`，`Analysis/Normed/Module/FiniteDimension.lean:331`，结合 `Submodule.eq_top_of_finrank_eq`，`LinearAlgebra/FiniteDimensional/Basic.lean:69`）。因此完整坏集在 `C` 中闭，连续像 `M` 为紧 Borel 集（`IsCompact.image_of_continuousOn`，`Topology/Compactness/Compact.lean:110`；`IsCompact.isClosed`，`Topology/Separation/Hausdorff.lean:600`）。对每个 `t`，`(Prod.mk t)⁻¹'M ⊆ H(t,·) '' {z∈Oₜ | ¬Surjective (B(t,z))}`，因为见证的首坐标必须是 `t`。对该开切片用归纳，得到每一截面测度零（空切片也成立），因而满足 `MeasureTheory.Measure.measure_prod_null_of_ae_null`（`MeasureTheory/Measure/Prod.lean:388`）的可测集与 a.e. 两项前提。这给的是 `(volume.prod volume) M=0`。`MeasureTheory.volume_preserving_piFinSuccAbove`（`MeasureTheory/Constructions/Pi.lean:819`）的方向是原目标到分裂目标；`QuasiMeasurePreserving.preimage_null`（`MeasureTheory/Measure/QuasiMeasurePreserving.lean:117`）给 `volume (σᵢ⁻¹'M)=0`。同一 `i` 须贯穿构图、剩余坐标及测度拆分。取 `e.source ∩ e⁻¹'ball (e x₀) ε` 即得所求原源开邻域，其内任意指定坏子集的实际像由上述零集覆盖。

## 3　全局收尾与参数版本

每个分支分别调用 `GlobalEmbedding.Paper.avoidance_image_null_of_locally_null`（`Paper/AvoidanceCountableLocalNull.lean:21–37`）。它只要求第二可数源和前面的开邻域合同，允许局部方向、核空间、半径依赖中心，也允许任意不可测的原始子集。有限维实空间分别由 `FiniteDimensional.proper_real`（`Analysis/Normed/Module/FiniteDimension.lean:555`）和 `secondCountable_of_proper`（`Topology/MetricSpace/ProperSpace.lean:66`）满足这项要求。最后用有限并及外测度单调性收尾；源坐标变换均不用搬运 Haar 测度。

**回到同一参数。** 若一族 `F : P p × X → Y` 在联合开集上光滑，`dim X=dim Y+1`，只在坏零点有总导数满射，则其正则水平图的核维为 `p+1`。在该图的真开集上对同一投影 `q=Prod.fst∘g : K → P p` 应用上述普通 Sard 目标，参数维即这里的 `m=p`。零水平集的开域芽给 `DF∘Dg=0`；若 `Dq` 满射，可在总导数的一个原像中消去其参数分量，从而材料导数也满射。这一局部论证已有 T26 源码 `EqualDimRegularZeros.lean:67–102` 作为可移植证明，且只用移动点自身的总满射。T26 的已验公头要求材料与靶等维，不能直接实例化到此族。仍须将真正的坏零点经图覆盖、在同一 `P p` 取零测并转换成 a.e. 同参数结论。原 Reference 的相对端区、实际扰动与可行参数选择另有几何输入。

对光滑开域情形，以上没有再索要一条整套非等维 Sard、可测投影或对参数的一阶 jet 次浸没定理。尚缺的是标量非平坦局部证明、正秩坐标与紧像的接合、按目标维数的归纳及参数应用。T29 的平坦合同与 T26、固定 Mathlib 和已发表的上游图/局部零测接口提供这条路线所需的分析工具。仅假设原函数为 \(C^2\) 时，标量双平坦处没有 T29 的三阶正则性，不能沿此路线直接宣称该更强版本。
