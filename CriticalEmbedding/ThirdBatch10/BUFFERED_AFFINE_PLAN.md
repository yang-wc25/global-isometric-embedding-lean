# TB10.N01 内的候选匿名仿射时间消费者（阶段一拟案）

拟头 954 B，Git 5194dbe56a76a92532e8837d742ef9f873aa105c，SHA-256 e247972dcbe14400b22fc33bfe33a4b365f0978fc21d3572218c1cd66ae161eb。仅一个 example，单独的 P、Y 宇宙；P 上显式的 MeasurableSpace 与 BorelSpace 表达原范数拓扑的自然 Borel，Y 只有可测结构。无新公名、无实施。

**已有出口与差别。** 项目 29351dba8920dc806f96f2702897a6ad2dbf48f9。ThirdBatch10/Checks.lean:10–45（258a7db6fea7fdcf57ae3e631a0b03d9094bff96）对有限欧氏横参、固定横向平移及固定时间中心、全域可测 f 和带密度源作估计，并已支付仿射时间导数的乘因子。C5 候选 992068d1a593bb67c255d200415579bb4af42cbc 从明给的可测缓冲和各纤维的环境芽得到一般标量法则。本例将这两项用于 p(y)、s₀(y) 仅可测且 r 只在实际闭盒像逐点 C¹ 的情形，自行得到 C5 所需的缓冲与联合可测性。ThirdBatch08/ACTUAL_SAMPLING_REUSE.md:18–42（d15f3f76bafc0b49722dfeb8569d4f125203108c）已经写明真实图、同一 ratio 与原源之间的物理识别义务。拟案不去生成这些输入。

**单直接导入。** 只取 CriticalEmbedding.ThirdBatch10.BufferedSubmersion，其原候选导入 ThirdBatch10.SubmersionSlicing。N01 经 NewBatch07.Sublevel.Boxes → Sublevel.Sublevel → Sublevel.Interpolation → Mathlib.Analysis.Calculus.ContDiff.Polynomial → ContDiff.Operations → ContDiff.Comp → ContDiff.Basic → ContDiff.Defs。其中 Interpolation 也导入 IteratedDeriv.Lemmas。Operations → Deriv.Inverse → Deriv.Comp 公开了实导数复合。另一条为 Boxes → Mathlib.MeasureTheory.Measure.Prod → Measure.OpenPos → Constructions.BorelSpace.Basic。N01 另经 JacobianOneDim → Deriv.MeanValue → Deriv.Mul。项目档为传统 import，以上 Mathlib 主链均实际读到 public import；Mathlib 固定 56a005855ea17e0b0958f73ec801ae140b0a1679。后续要验证本匿名例实际只导入 C5，且要先有其真实可导入产物。

可见性还逐层核对了声明与 Lake 的导入图。固定 Lean/Lake eb6cafb7290e8bd5f2937522d8d804f58f02bafc，src/lake/Lake/Build/Module.lean:246–253、289–298、659–661（Git 2c82aefd2a2f0df17e438ef03d9cfc542e9e506d）。传统根的 setup 将 !isModule 传作 nonModule；对子导入以 importAll || imp.isExported 判可达，并传播 nonModule。即使只跟踪上述 Mathlib 导出的边，目标声明也处于公开 section：ContDiff/Defs.lean:99、BorelSpace/Basic.lean:35 为 @[expose] public section，Deriv/Comp.lean:37 为 public section。这支持单导入预案，实际验收仍须 C5 与本例可编译。

**微图。**

1. 定义 Ψ(y,t)=(p(y),s₀(y)+at)、Φ=r∘Ψ。Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean:379、383、409 的 measurable_fst、measurable_snd、Measurable.prodMk 处理积坐标。实数 (u,t)↦u+at 连续，BorelSpace/Basic.lean:494 转为可测，与 (s₀∘fst,snd) 复合。于是 Ψ 联合可测，不要求 Y 上的拓扑。
2. 令 S={z | ContDiffAt ℝ 1 r z}、O=interior S。hreg 与 ContDiff/Defs.lean:1035 的 ContDiffAt.eventually（有限阶 1≠∞）及 Topology/Neighborhoods.lean:78 的 mem_interior_iff_mem_nhds 给 Ψ(B×I)⊆O。用 interior_subset 和 ContDiffAt.continuousAt（Defs:974）得到 r 在 O 上 ContinuousOn。Topology/ContinuousOn.lean:105–113 的 ContinuousOn.domRestrict 后接 Continuous.measurable。BorelSpace/Basic:198、223、397–406、658–660 支付 subtype、开集及 P×ℝ 的 Borel/可测实例，第二可数性由 ℝ 提供。
3. W=Ψ⁻¹O。它由 Ψ 可测和 O 开得可测。Constructions.lean:192、223–225 或 236–238 的 Measurable.subtype_map 给 Ψ:W→O 可测，复合得到 Φ|W 可测。对每个 y∈B，t∈I，u↦(p y,s₀ y+a u) 是从 ℝ 出发的环境连续曲线（Topology/Constructions/SumProd.lean:139）。用 Ψ(y,t)∈O、IsOpen.mem_nhds 和该曲线的 Tendsto 取得 ∀ᶠ u in 𝓝 t, (y,u)∈W。W 自身无须在 Y×ℝ 开。
4. 固定 y,t，记 g(s)=r(p y,s)、s*=s₀ y+a t。由 0<c≤|deriv g s*| 经 differentiableAt_of_deriv_ne_zero（Deriv/Basic:245）得真正 HasDerivAt。沿用原 Checks:36–40 的 hasDerivAt_id'、HasDerivAt.const_mul、HasDerivAt.const_add 与 Deriv/Comp.lean:244 的 HasDerivAt.comp，得到 Φ 沿 t 的导数为 (deriv g s*)·a。用 |a|=a 和 hfloor 得 a*c≤|∂ₜΦ|。两个端点均用环境导数，未假定时间单调方向的额外符号。
5. 将 B、μ、lo、hi、W、Φ 与前两项缓冲事实、乘积地板 a*c>0 直接传给唯一实名 map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer。返回的 AEM 与 map 属于同一 σ。原匿名验收需检查单 import、单 example、全类型复原、实际 C5 出现及原生严格编译；本阶段没有上述运行结果。

**H31 对应。** NewBatch06/FixedMaterialDivisorReserve.lean:72–75,78–91（8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9）定义同一加权谱比 actual 并在 K=closedBall(p₀,ρ)×Icc L R 逐点给 ContDiffAt∞ 及固定 p 的偏导 >μ₀/2。取 r=actual、c=μ₀/2、hc=half_pos hμ₀。调用者给可测 p,s₀ 和 Ψ(B×I)⊆K；hreg 由 ContDiffAt.of_le（Defs:970）降至1，hfloor 由偏导为正及 abs_of_pos 转换。得实际 Φ 的地板 aμ₀/2。若要求 s₀=τ∘p，H31:82–85 给 τ 在闭参数球每点光滑，τ|球可测，因球可测可用 C5 同款全域可测扩张后与 p 复合；在 B 上 p 入球时每条完整时间线与原中心相等。要统一收缩盒，可在 p₀ 用 τ 连续、τ(p₀)=t₀ 及 L<t₀<R 固定一个较小邻域和正余量，不从每点内点性凭空取全局余量。真实 draw 是否等于这些可测坐标及原密度、非零 opening 选轴和同一物理角芽另由原 owner 支付。如果物理 p 随切片 t 变化，导数有另一项，不能使用这个拟头。反向或空盒使 hreg、hfloor 的逐点量词空真；其余参数约束依旧。单点窗不取消这两个假设，μ 可以无限。

**固定源清单。** 项目与 Mathlib 各按上文 commit 全文读取。每行依次列完整 path、UTF-8 字节数和 Git blob。

```
CriticalEmbedding/ThirdBatch10/Checks.lean  2361  258a7db6fea7fdcf57ae3e631a0b03d9094bff96
CriticalEmbedding/ThirdBatch10/SubmersionSlicing.lean  4485  3cd89cfff3484a29c8370215d146bf67856eca7f
CriticalEmbedding/ThirdBatch10/verification/buffered-law-candidate-01/Producer.lean.txt  1814  992068d1a593bb67c255d200415579bb4af42cbc
CriticalEmbedding/NewBatch07/Sublevel/Boxes.lean  4825  78f18ee38a7555ece329753a473ae08de9fbdf8c
CriticalEmbedding/NewBatch07/Sublevel/Sublevel.lean  7560  8f97069823963a4c475abec9c4f69fca22658c6d
CriticalEmbedding/NewBatch07/Sublevel/Interpolation.lean  6882  99bb82c832a1a663c4aee7a1d3fad2e1ea0e4c68
CriticalEmbedding/NewBatch06/FixedMaterialDivisorReserve.lean  7972  8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9
CriticalEmbedding/ThirdBatch08/ACTUAL_SAMPLING_REUSE.md  15548  d15f3f76bafc0b49722dfeb8569d4f125203108c
CriticalEmbedding/ThirdBatch10/REMAINING_INPUTS.md  6535  1323823b3111df4c001305b00d337180417a376c
Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean  808  cc1e0ebe51a294f33391ca6d11aa1e3858084faa
Mathlib/Analysis/Calculus/ContDiff/Operations.lean  48056  c36d516222b580b03d899cddcf972f6447575dc9
Mathlib/Analysis/Calculus/ContDiff/Comp.lean  44691  e6c0c59e63096669d9f85c48ec8e52c43624d987
Mathlib/Analysis/Calculus/ContDiff/Basic.lean  32769  45aa7155c8026f4898151b11e63f2a6c368d2155
Mathlib/Analysis/Calculus/ContDiff/Defs.lean  64696  c589e5644a4a5d3317e398c306ec04bea45041fd
Mathlib/MeasureTheory/Measure/Prod.lean  64445  ebd90697174928d089cae1164c6e8909bb2dabbe
Mathlib/MeasureTheory/Measure/OpenPos.lean  12246  64b8663d129b8d5d7613fb2bf7583eabf3a4d1d3
Mathlib/MeasureTheory/Constructions/BorelSpace/Basic.lean  34536  a7ed6e2bc514a11e0020534b4fdcbbcaeee21481
Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean  49245  004cb1d61a3fe1089678116e8723cee7c418a3b2
Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean  37983  f87b7280cdf13b5533c20cf7f3b0c4c5a18202df
Mathlib/Topology/Neighborhoods.lean  17699  664a41d5be85fe2ca5e3b8b8e5ab2c71b4f61cc6
Mathlib/Topology/ContinuousOn.lean  47260  ae9b1fed563406afd23816912be75531ecd8eb6a
Mathlib/Topology/Constructions/SumProd.lean  49015  b682693bbef45a6064645ac2202e24766769dfd9
Mathlib/MeasureTheory/Function/JacobianOneDim.lean  30401  e8e59e8b1a5058fd591da48e9c70acae6fd1f8e3
Mathlib/Analysis/Calculus/Deriv/MeanValue.lean  29879  b72f134c66e2fc86a0ac93dd241629881b9e7d1b
Mathlib/Analysis/Calculus/Deriv/Add.lean  17175  b1150cfcf54801bb39462fba066219824afd062f
Mathlib/Analysis/Calculus/Deriv/Mul.lean  28796  40faa742a337d66ca4d56a9083b411290333584c
Mathlib/Analysis/Calculus/Deriv/Inverse.lean  9137  43a1ba77102e7cb7a846675d4fd3ec035120391f
Mathlib/Analysis/Calculus/Deriv/Comp.lean  20960  3d6cb1a2031a8745b122acae3c3b9b7ddcb4a73f
Mathlib/Analysis/Calculus/Deriv/Basic.lean  41752  64a3edebd48743d74c55c3c4c5df9066505f13b5
```
