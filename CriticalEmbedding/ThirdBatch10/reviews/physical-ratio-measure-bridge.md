# 从实际抽样球到 T8-B 的测度接口

令 `μ : Measure Y`，`ν := μ.prod (volume : Measure ℝ)`，外盒 `S := B ×ˢ Icc lo hi`，`M : ℝ≥0∞`。若 `MeasurableSet B`、`Measurable f`、在每个 y∈B 和每个 t∈[lo,hi] 有 |∂ₜf(y,t)|≥c>0，且实际抽样律 `Q ≤ M • ν.restrict S`，则已有接口给

\[
 Q.\mathrm{map}(f)\ \le\bigl(M\,\mu(B)\,(\mathrm{ofReal}(c))^{-1}\bigr)\,\mathrm{volume}.
\]

| 输入 | 固定版本可直接使用的声明 |
| --- | --- |
| 实际球或分层集 K⊆S，密度 w 对 ν.restrict K 几乎处处 ≤M | `MeasureTheory.withDensity_mono` 与 `withDensity_const` 给 `(ν.restrict K).withDensity w ≤ M • ν.restrict K`。`Measure.restrict_mono_set ν hKS` 放大到 S。若物理源写成 `(ν.withDensity w).restrict K`，对可测 K 用 `MeasureTheory.restrict_withDensity hK w`，不需 w 可测或 μ 为 SFinite。若已知 Q≤M•ν 且 Q 几乎处处落在 S，改用 `Measure.restrict_eq_self_of_ae_mem`、`Measure.restrict_mono_measure`、`Measure.restrict_smul`。 |
| 盒支配 → 同一 f 的推前 | `Measure.map_mono hdom hf`，继以 `Measure.map_smul M hf.aemeasurable`，再代入 `CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge μ hB hc hf hfloor`。缩放后的测度比较可逐可测集用 `Measure.smul_apply`。若已从 N01 得到 σ.map f≤C•volume，且密度上界 D 为 ℝ≥0，B07 的 `Sublevel.map_withDensity_le_of_map_le_smul σ volume f hf ρ D hρ hmap` 可一次传到 (σ.withDensity ρ).map f。它要求 f 对 σ 几乎处处可测。仅就测度序的运输，`Measure.map_mono_of_aemeasurable hdom hf₀` 还可使用支配方测度下的几乎处处可测性。 |
| 同一谱比 → 算术坏事件 | 已有 `CriticalEmbedding.ThirdBatch08.measure_diophantine_failure_le_of_dominated_prod_Icc` 接收上述外盒、同一 Q/M/hdom，另需 `R : ℕ`、0≤ε≤1、Q 几乎处处 f∈[−R,R]。它在正文内调用 N01，得到 Q 上事件质量 ≤ 上式系数乘 `ENNReal.ofReal (4*(2*(R:ℝ)+3)*ε)`。B06 的物理谱窗可在符号、范围、同一函数身份落实后供给值域；把物理源推入该坐标的身份仍由实际图表给出。 |

**有限子盒。** 设 `I : Finset ι`、Kᵢ 覆盖 Q 几乎所有质量，Qᵢ=Q.restrict Kᵢ。用 `Measure.restrict_eq_self_of_ae_mem`，继以 `Measure.restrict_biUnion_le I.countable_toSet`、`Measure.sum_coe_finset I`，得 Q≤∑ᵢQᵢ；此上界允许重叠。若确实要等式，`Measure.restrict_biUnion_finset` 的前提为 I 上的两两不交和各 Kᵢ 可测。对同一全局可测 f，`Measure.map_add`、`Measure.map_zero` 给有限和的推前；`Measure.finsetSum_apply` 可直接逐集求和。若每片用不同坐标，须先在各 Qᵢ 上认出同一观测量的推前，可用 `Measure.map_map` 与 `Measure.map_congr`，再在共同目标 ℝ 上求和。因此上界系数为 ∑ᵢ Mᵢ μᵢ(Bᵢ)/(ofReal cᵢ)，得到固定常数需控制这个和。

**任意 μ 的适用范围。** N01 内用 B07 `prod_measure_le_of_section_le`，仅第二因子需 `SFinite`，此处为实 Lebesgue 测度。上述支配及有限求和均无需 μ 或 Q 的有限性、σ 有限性或归一化。固定 Mathlib 的 `Measure.prod_restrict` 要求两个因子都 `SFinite`；保留 `(μ.prod volume).restrict S` 即可。取有限实数密度常数时需给实际 M、μ B 的有限界。若在宽坐标使用物理仿射收缩 δ>0，B07 的 `map_restrict_withDensity_affine_le` 可从给定 Haar 密度推出 M≤Cδ⁻ᵈ；再给出实际横截质量 μ B≤C′δᵈ⁻¹ 和独立于 δ 的导数下界 c>0，便得到单片边缘密度 O(1/δ)。f 若只在缓冲区定义，N01 仍需可测代表和每条闭切片（含端点）的环境导数；单纯 Q-几乎处处相等能运输推前，不能运输导数。此处用到的 Mathlib 位置为 `Measure/Map.lean` 117、142、213，`Measure/Restrict.lean` 89–97、193、347、530–540，`Measure/Sum.lean` 109–115，`Measure/WithDensity.lean` 102、198、233，`Measure/Prod.lean` 224、703、794。
