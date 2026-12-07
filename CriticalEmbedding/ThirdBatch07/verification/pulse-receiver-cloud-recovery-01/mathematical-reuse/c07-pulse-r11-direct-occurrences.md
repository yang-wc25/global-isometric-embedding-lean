# 同一实际供者的发生项直接进入 R11

固定一个实际供者 `a` 和有限发生项表，以每个发生项的唯一编号为 `ι` 的元素，以路由到 `a` 的编号集为 `I : Finset ι`。例如将原材料行、有序来源对、恢复后的 paid shift、copy、实 quadrature 和重复发生序号合为编号，再取实际表的有限子集。即使两个编号的终端字符、相位、支付列或空间材料函数完全相同，也保留两个编号。`StrongCoefficientBudgetChecks.lean:24–43` 的 R11 冻结头允许任意 `φ : ι → D → ℝ`、`angle : ι → ℝ` 和逐编号 `r : ι → {w : ℝ // 0 < w}`；正则、非负、宽比和导数条件均只量化 `e ∈ I`。其余编号可任取域正确的延拓。

**代入同一函数。** 对每个 `e ∈ I`，给其真实终端相位 `φₑ`、实常数相移 `αₑ` 和带符号的物理慢系数 `qₑ`。在同一 chart 记 `point(y)=c+s•y`、`θₑ(y)=αₑ+nativePhase φₑ c s y`。余弦项以 `angle(e)=αₑ` 输入；正弦项以 `angle(e)=αₑ−π/2` 输入，依据 `Real.cos_sub_pi_div_two (θₑ(y))` 及实数加法结合交换。两者都产生 `qₑ(point y) * cos(angle(e)+nativePhase φₑ c s y)`。相位函数可重复，偏移须为实常数。若原结构含另一个空间依赖的慢偏移，先把其真实旋转放入两种材料系数，支付这些系数的物理导数。

**把价格和宽分别给每个发生项。** 固定 `J,I,φ,K,Ω`，其中 `K` 紧、`Ω` 开、`K ⊆ Ω`、每个 `φₑ` 在 `Ω` 上光滑。用同一脉冲 R13 值界以及实际有符号支付常量和掩码值界给 `Vₑ ≥ 0`。此时便可选 `Bₐ>0`。冻结证明给出的一个见证为 `1+Σₑ 2^(J+1)(Vₑ+1)Pₑ`，其中 `Pₑ>0` 来自同一固定相位与紧集的公开 `NativePhaseJets.exists_native_periodic_profile_jet_bound`。`Bₐ` 需要保留真实发生项数及其常量乘数；即使某些带符号项最后相消也允许保留它们。若将此数用于 C 前的供者首价，前定或统一的须是这张有限表和其中的 `Vₑ,Pₑ` 预算。

其后给 `Qₑ ≥ 0`。对于实际 `qₑ=κₑ χₑ πₑ ρₑ`，R14 III 加原 `JetBudget.smul` 两次和 `const_smul` 给 `rₑ=min(rχₑ,min(rπₑ,rρₑ))` 上的原始价格。R11 可直接用各自 `rₑ`，对每个编号在 `Ω` 检查 `C^(J+1)`，在 `point '' S` 检查 `|qₑ|≤Vₑ` 及所有 `1≤k≤J+1` 的 `rₑ^k ‖D^k qₑ‖≤Qₑ`。取共同 `δₐ=(1+ΣₑQₑ)⁻¹`。依冻结头，再给 `0<s≤1`、每个 `s/rₑ≤δₐ`、`O` 开、`S⊆O`、`point(O)⊆Ω` 及 `point(S)⊆K`，得到同一带符号函数和的 `JetBudget (J+1) nativeScale O S ... Bₐ`。每个发生项先独立降其三物理宽；跨发生项无须再取最小宽或先合并重复相位。当 `I=∅` 时，实际和为零，`δₐ=1`，所有逐编号条件真空，见证 `Bₐ=1` 适用。

**实际调用的边界。** 原 owner 须提供真实 `bₐ` 等于上述路由函数和在 `O` 上的恒等式，或足够的开域正则与每个求导点的 germ；仅在一般 `S` 上取值相等无法传递所有导数。`πₑ` 的高阶原宽价格、真实相位与同一历史的脉冲/法向列以及支付关系仍需原 owner 供给。于是保持原 `bₐ` 和真实列不变，可以继续 R12 的归一化强供者 Gram 计算。R11 是同文件的私有消费证明；独立模块可按其计算调用公开的 `NativePhaseJets.exists_native_periodic_profile_jet_bound`（`:107`）、`NativeCircleJets.previous_width_positiveJets`（`:101`）和 `NativeAccelerationJets.JetBudget.smul/add/le`（`:67/:73/:30`）等原操作，或在该私有证明可见的文件内直接使用它。

对应 `CriticalEmbedding/ThirdBatch07/StrongCoefficientBudgetChecks.lean` 的冻结源为 7165B，Git `c2c6a2fd68d42ecbb35cfc5b59c263a1a9661361`。真实路由账原件在 `d04c742563a84f09f6248d2f6c2ad4c2aba503e5` 的 `CriticalEmbedding/ThirdBatch07/verification/signed-occurrence-runtime-recovery-01/reuse/occurrence-routing.md`。固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean:470` 提供所用余弦恒等式。此件是接口与量词核查。
