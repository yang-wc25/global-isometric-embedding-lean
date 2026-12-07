# R13/R14 → R11/R12：固定掩码与局部支付列

对同一实际支付发生项取 `g=J+1`。在已识别带符号慢系数 `qₑ=κₑ χₑ πₑ ρₑ`、实际终端字符和支付列之后，以下两处可以消费已有定理。它们确定了还须由原历史构造给出的输入。

## 已选择的有限掩码有直接旧宽价格

1. `existsPreselectedNormalizedCopyPartitions` 在每个实际 `π∈menu` 上公开全部 `πᵢ` 光滑、非负；对于给定紧的共同慢支撑 `Kpay` 和开 good-copy 覆盖，选出的同一 `π` 满足 `Σπᵢ=1` 于 `Kpay` 的邻域、每个闭支撑落入自己的好域，并分解以后任给的受支撑系数。因此 `πᵢ≤1` 在 `Kpay` 上成立，R13 的数值支付足够。若采用明确的 `normalizedCopyMask` 公式，可直接用 `normalizedCopyMask_spec` 给出的全域和≤1。站点菜单的实际 `χ` 公开光滑且值在 `[0,1]`。需保留同一选择见证、同一扣款目的与真实 copy 对应。
2. 先固定有限选出的 `χ,π` 以及实际 chart 与紧材料缓冲 `Kobsᵢ ⊂ Uᵢ`，之后待选的物理观测场点均落入 `Kobsᵢ`。它与上一步供者分配的 `Kpay` 可以是不同紧集。`compactChartFiniteOrders` 对有限 label、每个真实物理函数 `fᵢ` 在开 `Uᵢ` 上 `C^g`、各 `Kobsᵢ` 紧，一次给 `M>0` 控制 `0≤j≤g` 的所有 `‖D^j fᵢ‖`。对标准流形图，`compactManifoldChartFiniteOrders` 对实际 `fᵢ ∘ extChartAt(...).symm` 给相应估计；任意其他相容图需要其真实坐标正则和紧域 containment。`point(y)=c+s•y` 的中心和尺度可在后面量化。
3. 这直接构成掩码的物理宽 `1` 的 `JetBudget`；对任意需用的 `0<r≤rmax`，价格 `max(1,rmax)^g M` 同样有效。单个发生项可使用 `min(1,rpulseₑ)` 后应用两次 `JetBudget.smul`。若采用任意预给的 `s`，仍须检验其相对这一真实物理宽的宽比；H7 自主选择末尺度时可同时施加全部发生项的宽比。R11 的 C 前 `Vₑ` 仅用数值与真乘数；这个掩码导数价格进入后选的 `Qₑ`。若全部这些掩码实际上已经先于 C 固定，`M` 也可以先选。
4. 对一个随历史变化的有限切片，`∀ history, ∃ M(history)` 本身不能产生先于后继尺度的 `M`。预选 **可数** 菜单只保证可事先检测；若实际取出的成员仍依赖后选的参数，需证明统一性。可替代输入是同一实际掩码在包含所有待选参数的紧集 `A` 上联合 `C^g`、有开域包含 `A × Kobs`，此时 `compactSmoothParameterFiniteOrdersOn` 已给一个共同 `M`。宽区间 `(0,rmax]` 的非闭退化端并不自动满足紧参数条件。原构造应识别有资格的实际选定有限数组或已统一的家族。光滑以后再选同一终端 `s` 也不应反过来用该 `s` 选上述价格。

## 真支付列只在自己的好域给定时

设付费发生项实件的物理慢支撑被闭集 `Aₐ` 包住，`Aₐ⊂Gₐ`，`Gₐ` 是同一真实法向列 `Uₐ` 可用的开域；所有对应的终端读数仍只在这些慢支撑上非零。流形或物理有限维 chart 上，用 `exists_contMDiffMap_zero_one_nhds_of_isClosed` 取两个不交闭集 `Gₐᶜ,Aₐ`，得到 `[0,1]` 值的光滑 `λₐ`，它在前者的邻域为零，后者的邻域为一。于是 `tsupport λₐ⊂Gₐ`。`NewBatch09.ClosedObservationCutoff:16` 已对真实图目标写出此构造；对一般好域直接用原 Mathlib 声明即可。需要统一导数时，先在物理坐标选定这批外截断，按上一节给它们一个共同价格。

在 `Gₐ` 上令 `Ũₐ=λₐ•Uₐ`，域外取零；若 `Uₐ` 本已作任意全域延拓，使用逐点乘法得到同一函数。在 `tsupport λₐ` 内用原列的同一光滑 germ，在其补集上 `λₐ` 邻域恒零，因此 `Ũₐ` 也邻域恒零。`SupportedNormalRegularity:42` 展示 `contMDiff_of_tsupport` 的已用路线。数值上 `‖Ũₐ‖≤1` 只需在 `λₐ` 非零的观测处 `‖Uₐ‖≤1`；高阶上则须给包含 **整个** `tsupport λₐ` 的好域中所需观测处原列的真原宽正阶价格，而非只给 `bₐ≠0` 的点。将原列零阶界和正阶价格组成在这部分窗口上的 `JetBudget`，与 `λₐ` 同宽乘积付 `2^g Mλ MU`，支撑外用零 germ。再由 `previous_width_positiveJets` 得 native 列的 `(s/rcolₐ) Qcolₐ`。`H1FixedCoverTransport:158` 对已经选定的真实运输列和紧图块给全部原始导数；它量化实际列在先，不能自行提供对所有将选历史的共同价格。

终端坐标中应实际取 `Vdₐ(y)=Ũₐ(point y)`，并由原表证明 `tsupport bₐ ∩ O ⊆ point ⁻¹' Aₐ`。由于 `λₐ=1` 于 `Aₐ` 的邻域，`bₐ(y)•Ũₐ(point y)=bₐ(y)•Uₐ(point y)` 在每个真实项所在的开图上恒等，包括系数为零处。故位置和、该和的导数和整体 Gram 一致。若同一字符的发生项使用不同保护 copy，可把 R12 的有限索引取为实际列与 copy 的组合，必要时细到每个发生项。此时应先给**整份强位置**的同域恒等，给每行自己的真实上界；同轴跨行的全部有序交叉仍在整个和的 Gram 中。新 multiplicities 影响 `ΣB` 和 `ΣQcol` 的有限上界，必须与 C 前固定的分解一致。

也可只用已有接口作逐点 germ 消费，避免人为增加一个全域列的导数购买。对 `x∈O`，令 active 为 `x∈tsupport bₐ` 的有限列；需有这些真支撑处的同一好开域 `Gₐ`。取 `Oₓ` 为 `O`、active 各物理好域在 `point` 下的原像、与其余列各自 native 支撑补集的交。用同一有限支付表，在整条 germ `Oₓ` 上保留 active 真列，将其余列暂取恒零；相应 `bₐ` 已在整个 `Oₓ` 为零。原位置和在此开域恒等。active 列须在 `S∩Oₓ` 有相应值/正阶价格，inactive 零列满足相同非负价格；若一条 active 列仅在自己闭支撑上有数值价格，可在 `x∈S` 时把局部观测集取 `{x}`，另以空观测集取得任意 `x∈O` 所需的局部光滑。保持原 `L,B,Qcol`，故每个 `x` 都可复用同一预先选定的 R12 常数与阈值。逐点预算由相等 germ 的 iteratedFDeriv 传回；`contDiffOn_of_locally_contDiffOn` 拼合开域正则。这个选择适合只有 active 支撑上的统一原列界时使用。R12 的私证仅在定义文件内可调，可复用的是其 Q2 公开计算。

## 量词与剩余交付

先给真实有限路由、每个物理弱脉冲的真值和相位的前定预算，给 R11 的 `Bₐ`，再确定强 Gram 对 `C⁻²` 的常数。其后实际 `Qₑ,Qcolₐ` 需要对仍待选择的历史/宽统一；按原 `δ=(1+ΣQ)⁻¹` 选阈值，最后选择共同 `s` 满足所有发生项与列的宽比。可以用已有截断和紧图接口完成此处的局部分析。剩余输入是全族适用的真实选区/支撑、同一 `bₐ` 与带符号发生项表逐图相等、同一旧列/物理脉冲的识别及其历史统一的原宽 jets。这些 H6/H7 几何输入由原 installation/election 构造提供。四个候选的原生验证独立进行；此核查没有新增证明或验收。

## 固定源码

原仓库树 `d168aac74c00c613596481203a011b8d9bff09c8`，下列行号与完整 Git blob 对应。

| 文件与行 | Git blob | 本次消费 |
| --- | --- | --- |
| `CriticalEmbedding/Coefficients/Continuation/FiniteOrderBounds.lean:36,144` | `c00c4b368584ea830e576200b14650a90347e683` | 局部有限族/紧参数联合光滑的逐阶界 |
| `CriticalEmbedding/Coefficients/Continuation/ManifoldFiniteOrder.lean:47,100` | `c90d45deded4e0336948c20f39d96ca9c529aeaf` | 标准图中的流形函数与参数族 |
| `CriticalEmbedding/Coefficients/Continuation/PreselectedCopyPartition.lean:26,64` | `8bd29347be6065900e47fee5bcbb536f96e8a262` | 显式归一化公式、可选菜单的实际公开条件 |
| `CriticalEmbedding/Coefficients/Continuation/PreselectedSiteCutoffs.lean:22` | `b55ec2315d1a2fb723bba06595515ebf50e8ff8f` | 站点截断的值、支撑与开核心 |
| `CriticalEmbedding/Incidence/GoodCopyPartition.lean:44,53,70,80` | `30b8fbe62bbabf82ae21893aebd72e3010fbca51` | 同一好域分配、支撑、强度及真函数等式 |
| `CriticalEmbedding/Installation/H1FixedCoverTransport.lean:105,158` | `be7f6c6c490800be18a9f2d15671583b559b16c4` | 局部真实运输列、选定列的紧图界 |
| `CriticalEmbedding/NewBatch09/Normal/ClosedObservationCutoff.lean:16` | `9da138022274493c1a9a0fd8a90f2c2b8f04f2c5` | 闭观测集的外部截断，专化为图目标 |
| `CriticalEmbedding/NewBatch09/Normal/SupportedNormalRegularity.lean:42` | `0935a5572850eecd404298a48cd2f1812d6c2655` | 由真支撑的局部光滑推出全局光滑的既有用法 |
| `CriticalEmbedding/Installation/NativeCircleJets.lean:101` | `a5f6a0d3ab6f72431a6dad76c1d236e79f57a836` | 真实旧宽正阶导数拉回终端 chart |
| `CriticalEmbedding/Installation/NativeAccelerationJets.lean:67` | `ee71b7160c7c263dea1551c6d3897382b15b3701` | 同一物理宽的标量乘法 |

Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`：`Mathlib/Geometry/Manifold/PartitionOfUnity.lean:509`（不交闭集的邻域取值），`Mathlib/Topology/Algebra/Support.lean:168`（`tsupport_smul_subset_left`），`Mathlib/Analysis/Calculus/ContDiff/Defs.lean:586`（开域内局部光滑拼合）。固定原稿 `60a95780c6dbbfca98a43b67b6837965cf17ff1d` 的 TeX 695–714 指定站点强度平台和好复制域，2191–2209 给出慢导数的 H7 价，2249–2267 给出选择顺序。R11/R12 的私有量词原头在 `ThirdBatch07/StrongCoefficientBudgetChecks.lean:24`、`ThirdBatch07/StrongDonorUniformGramChecks.lean:13`。
