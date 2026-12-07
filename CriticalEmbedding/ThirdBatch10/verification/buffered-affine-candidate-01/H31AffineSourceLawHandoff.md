# H31 的可测命中时间和同一实际源律

固定项目参考提交 `8b71041425718dd95b0fa25608e907258570cabb`，固定 Mathlib 为 `56a005855ea17e0b0958f73ec801ae140b0a1679`。本文是接口交接。C5.A1 的 3494 字节匿名例 `f489806c147db735cc3675f4e0b650a427e72e6c` 和 5815 字节私有重演均仅经静审。下游可以在自己的证明中实例化该论证。Lean 不会为这一匿名例提供可供下游引用的稳定公名。公名 `map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer` 属于 C5 的 1814 字节候选 `992068d1a593bb67c255d200415579bb4af42cbc`，在此固定提交尚无规范可导入文件及原生验收。

## 保留 H31 给出的同一读数和共同窗口

一次解构 `NewBatch06.exists_fixedMaterial_physical_shifted_divisor_reserve`，保留同一组矩阵及由它们得到的实标量函数 A、参考点 p₀、命中时间 τ、ρ>0、L<t₀<R 和导数参数 m>0。设 K 为中心 p₀、半径 ρ 的闭球。H31 在每个 p∈K 给出 τ 的环境光滑性，且在每个 s∈[L,R] 给出 A 在 (p,s) 的环境光滑性和 m/2 < ∂ₛA(p,s)。此处导数始终固定 p。H31 使用完备范数参数空间，选择其 Borel 结构即可接入 A1。来源为 `CriticalEmbedding/NewBatch06/FixedMaterialDivisorReserve.lean` 第 73–102 行，Git `8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9`。

设可测 p:Y→P，横截集 B 可测且 p(B)⊆K。K 可测，τ 在 K 上连续。在 K 外取常数 t₀，得到可测的 τ̃，且在 B 上 τ̃(p(y))=τ(p(y))。可直接使用 `ContinuousOn.measurable_piecewise`，见 Mathlib `MeasureTheory/Constructions/BorelSpace/Basic.lean` 第 524 行。这一步只处理中心的联合可测性，切片求导时中心固定。

设 a>0，I=[lo,hi]。所需的窗口条件是对每个 y∈B 和每个 t∈I 都有 τ(p(y))+at∈[L,R]。一个具体选法是取 δ=min(t₀−L,R−t₀)/3，在 p₀ 的邻域内使 |τ(p)−t₀|<δ，再取 a·max(|lo|,|hi|)≤δ。所得整片落在 (L,R)，包含两个端点。τ 在 p₀ 连续且 τ(p₀)=t₀ 已足够。若为此缩小 B，仍须让实际源满足新盒的支配条件，或另行计入被舍去部分的质量。

## 从参考受限积测度转移到实际抽样律

写 σ=(μ.prod volume).restrict(B×I)，Φ(y,t)=A(p(y),τ̃(p(y))+at)。原 A1 的同体论证以 s₀=τ̃∘p、c=m/2 给出 Φ 对 σ 的 AEMeasurable，以及 σ.map Φ ≤ C₀ • volume，其中 C₀=μ(B)·(ENNReal.ofReal(a·(m/2)))⁻¹。μ 可为任意横截测度，整个闭片的外部导数条件来自同一 A。

在同一个 Y×ℝ 源上，给定真正的测度支配 Q≤D • σ，D:ℝ≥0∞。由 `Measure.absolutelyContinuous_of_le_smul` 得 Q≪σ。若 hΦ 是上段的 AEMeasurable，则 `hΦ.mono_ac` 给出 Q 下的可测性。`Measure.map_mono_of_aemeasurable` 作用于支配和 `hΦ.smul_measure D`，再用 `Measure.map_smul D hΦ`、标量乘法单调性与 `smul_smul`，得到 Q.map Φ ≤ (D·C₀) • volume。这些调用对 D=0、D=∞ 同样成立。得到有限概率数值另需有限的实际乘积界。若 Q 是有界密度，B07 `map_withDensity_le_of_map_le_smul` 为该特例提供直接接口。来源为 Mathlib `Measure/AbsolutelyContinuous.lean` 第 165 行、`Measure/AEMeasurable.lean` 第 366 行、`Measure/Map.lean` 第 142 行和项目 `NewBatch07/Sublevel/InverseChartMeasure.lean` 第 50 行，项目 Git `e47d9c3b9ab18e60be1f055536ddfb723cb95b4f`。

若最初给的是另一空间 Ω 上的抽样律 Q₀，需给出实际坐标 T:Ω→Y×ℝ、T 对 Q₀ 的 AEMeasurable、Q=Q₀.map T，并把物理读数 G 与 Φ∘T 在 Q₀ 下几乎处处识别。将 `map_map_of_aemeasurable` 应用于 Φ 对 Q 的 AEMeasurable 和 T 对 Q₀ 的 AEMeasurable，再以 `Measure.map_congr` 替换同源读数，得到 Q₀.map G ≤ (D·C₀) • volume。两处具体接口见 Mathlib `Measure/AEMeasurable.lean` 第 160 行及 `Measure/Map.lean` 第 130 行。进入 Haar 分轴、非线性换图或有界密度计算的系数统一计入这一个实际 D。

TB08 的 `FIXED_MATERIAL_SOURCE_SKETCH.md`（Git `4e4e1a127412e3bc5f51231f86e640a8fe613aff`）处理固定材料点的一维源。`ACTUAL_SAMPLING_REUSE.md`（Git `d15f3f76bafc0b49722dfeb8569d4f125203108c`）保留实际图和抽样律的识别义务。以上组合沿用这些边界。若 a=r_Sh^σ，要得到随 h 的统一估计，物理负责人仍须交付同一非零开口、真实纵向方向和读数胚、整个收缩盒，以及关于 h 一致的 m、r_S、D、μ(B) 等量的适当上下界。
