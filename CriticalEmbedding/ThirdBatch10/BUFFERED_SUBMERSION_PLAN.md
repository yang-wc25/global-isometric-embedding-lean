# N01.C5 可导入的缓冲切片定理：同一原始读数的受限源测度

唯一拟议规范文件为 `CriticalEmbedding/ThirdBatch10/BufferedSubmersion.lean`，接口为 `CriticalEmbedding/ThirdBatch10/interfaces/N01BufferedLaw.lean.txt`。当前仅有 notes/proof 下的无体提案；其头 826B，Git `c346d9dcdccecb129e07d5da8c3651aa11ca842b`。单一 import 为已有 N01 的 SubmersionSlicing。仅公开 `CriticalEmbedding.ThirdBatch10.map_restrict_prod_Icc_le_of_abs_deriv_ge_on_buffer`，不引入结构、通用延拓定义或额外公名。先前 2948B 的谱比缓冲交接及 C4 边界补记已给这条数学路线；新出口使该路线可被其他 Lean 模块直接导入和调用。实值读数及地板来自调用者，N01 仍负责一维换元和积测度切片。

**合同。** 以任意可测空间 Y 和任意测度 μ 为横向来源。W 是 Y×ℝ 的可测子集，原始总函数 f 的限制 f|W 联合可测。在每个 (y,t)∈B×Icc(lo,hi) 假设 W_y 是 t 在环境实线上的邻域，且原 f 的环境纵导数绝对值至少 c>0。目标同时给出原 f 对 σ=(μ.prod volume).restrict(B×Icc(lo,hi)) 的 AEMeasurable，以及原 σ.map f 的 N01 上界 μ(B)·(ENNReal.ofReal c)⁻¹ 倍 volume；W 外的 f 可以任意。不需要 Y 的拓扑、W 在乘积中开、μ 为 SFinite、f 全域可测或横向可微。

| 步 | 依赖与可检验结果 |
| --- | --- |
| C5.1 | 对共同 W 使用 `MeasurableEmbedding.subtype_coe hW` 和 `MeasurableEmbedding.exists_measurable_extend`，后者还需每个全域点处的实数类型非空。取 0 作见证，得到一个全域可测 f′ 及 f′∘Subtype.val=f\|W。在 W 每点评价此函数等式。 |
| C5.2 | 对每个 y∈B、t∈Icc 利用 hbuffer 和 C5.1 得两切片在 𝓝t 相等。由 `Filter.EventuallyEq.deriv_eq` 把原环境地板转给 f′，包括两个端点。这里不以 AE 等式传递导数。 |
| C5.3 | 将 C5.1 的可测性和 C5.2 的整窗地板送入 `map_restrict_prod_Icc_le_of_abs_deriv_ge`，得到同一 σ 下 f′ 的推前界，使用一次原系数。 |
| C5.4 | `Filter.Eventually.self_of_nhds` 从 hbuffer 导出 B×Icc⊆W，无须额外包含假设。故 f=f′ 于盒上。`Set.EqOn.aeEq_restrict` 配合 hB.prod measurableSet_Icc 给 heq : f =ᵐ[σ] f′。 |
| C5.5 | 由 f′ 可测、`Measurable.aemeasurable` 和 `AEMeasurable.congr` 对 heq.symm 得 AEMeasurable f σ。`Measure.map_congr heq` 把 C5.3 的界转回字面的 σ.map f。 |
| C5.6 | 若获认领且阶段一固定提交经主控和独审全文读回，再实施唯一公共定理。按已发布头机械剥体核对。独立查询应导入规范模块，直接对实际公名作全类型 #check、匿名逐参数重应用及 #print axioms。实际 target、strict、导入查询及 default 日志方能给出原生验收结果。 |

**复用检查。** 复用角色报告，在 main `4b9c42699ed2865d54b6d3bda33b28c3c757e3df` 对照 1523 个规范 Lean blob 和 955 条 Issue 正文，未见同型出口。B07 的 `Sublevel.exists_localized_measurable_family` 处理带拓扑 host 的切片可测族。原 T8-B/J1 接口要求全域可测的标量；本头只给原 f 对 σ 的几乎处处可测性。C4 则接收全域联合可测的两张原始表。这里仅直接调用 N01，不改变这些既有接口的前件。

固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的源码位置为 `MeasureTheory/MeasurableSpace/Embedding.lean:86,113`（测度嵌入和全域延拓）、`Analysis/Calculus/Deriv/Basic.lean:639`（环境芽导数）、`Topology/Neighborhoods.lean:89`、`MeasureTheory/Measure/Restrict.lean:647`、`MeasureTheory/Measure/MeasureSpaceDef.lean:423,445`、`MeasureTheory/Measure/Map.lean:130`。N01 的已发布声明在 `ThirdBatch10/SubmersionSlicing.lean:72`。

**边界与前件。** 空 B、反向区间或单点区间使 σ=0，因为右因子是实 Lebesgue 测度，`Measure.prod_prod`（`MeasureTheory/Measure/Prod.lean:224,234`）只需其 SFinite；μ(B)=∞ 时仍有 ∞·0=0。单点区间的点态地板仍是本头的真实假设。μ(B)=∞ 时所得扩展实界仍消去体积零的目标，对于正体积目标通常不提供有限密度常数。

例如令 Y={0,1} 取平凡 σ 代数，B=Y，I=[0,1]，W=Y×(−1,2)。取 f(y,t)=t 于 W 内，W 外取指标 1_{y=1}。它在 W 内联合可测，盒上环境导数恒为 1；它在全域不可测，因为沿可测截面 y↦(y,3) 的限制是非可测指标。合同因此允许原 N01 不能拿原 f 直接调用的数据。hbuffer 是在同一个闭区间上对可测延拓一次调用 N01、包括端点传导数的充分条件。单在 [0,1] 相等的 t 和 |t| 其环境导数在 0 分别为 1 和 Lean 总化的 0。就最终测度界而言这一端点条件并非必要：若只有 W 包含整盒，可另对递增的内闭区间使用 N01，穷尽开区间后用两端零测度；这条不同路线不属于本提案。原几何样本的选择、实际相位与源密度仍由原所有者提供。
