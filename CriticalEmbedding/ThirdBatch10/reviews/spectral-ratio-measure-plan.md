# N01.C2 候选：既有谱比的完整切片 law

拟在 CriticalEmbedding/ThirdBatch10/SpectralRatioMeasureCheck.lean 放一个匿名 example；拟无体接口 N01SpectralRatio.lean.txt，当前只放 notes/proof/n01-spectral-ratio-interface.lean.txt。正文的 map 直接使用 CriticalEmbedding.NewBatch06.spectralRatio (u z) 4；零新公名、无另一个谱比定义。B06/SpectralRatio.lean 28、76 行的原对象和平方等式实际核对。已有 spectralRatio_deriv_ne_zero 仅用于过零点的非零性；这里要在整个 |u|≤U 上得到显式下界。N01 已有全 Icc 的任意横截测度推广。共同回读前不写证明体。

| 项 | 直接依赖 | 要交付的内部推导 |
| --- | --- | --- |
| C1 | B06.spectralRatio_eq_square（d=4）及数值等式 Real.sqrt 4 = 2（norm_num） | 点态将 B06 的真实函数读作 ((v+√(v²+4))/2)²；经函数外延仅在证明内改写。该表达式全域连续，接 hu 的可测性。 |
| C2 | C1、B06.spectral_gap、HasDerivAt.sqrt、add、div_const、pow、Real.sq_sqrt | 内函数 v²+4 总正，令 s=√(v²+4)；真实导数为 2R(v)/s，β=(v+s)/2>0。先给 HasDerivAt，再读成 deriv；不把未验证的候选斜率传给 N01。 |
| C3 | C1、C2、Real.sqrt_le_iff、|v|≤U | (s−v)(s+v)=4，所以 β=2/(s−v)。先取 s≤|v|+2≤U+2 与 −v≤U 得 s−v≤2(1+U)，故 β≥1/(1+U)。再用 s≤U+2≤2(1+U)，得到 2β²/s≥1/(1+U)³。U=v=0 时仍为等号。 |
| C4 | C2、C3、hα、hbound、hfloor、differentiableAt_of_deriv_ne_zero 和 HasDerivAt.comp | 对每个 y∈B、t∈Icc，从原切片总化导数的绝对值正下界推出非零，因而在环境 ℝ 真可微。实链式法则和 abs_mul 给当前复合切片下界 α/(1+U)³。左右端点、单点或空区间无额外区间顺序前件。 |
| C5 | C1、C4、map_restrict_prod_Icc_le_of_abs_deriv_ge | 正常数 c=α/(1+U)³、同一 μ、B、Icc、可测复合函数直接给原 map 的测度不等式，包括 μ(B)=∞。不额外假定 C¹、Fintype、IsFiniteMeasure 或 SFinite。 |
| C6 | C5 的独立完整类型查询、实际原生收据 | 检查真实 B06/N01 两个公名、一个匿名体、零替代公理，保全所有失败记录；目标、独立查询及项目 Lake 的通过须另有真实运行。 |

计划仅两条直接 import。B06 原文件 public import Mathlib.Analysis.SpecialFunctions.Sqrt 和一阶导数、实代数等模块；N01 原模块提供 Measure.map、prod、restrict、volume 和切片定理。这个例子从给定有界 submersion 坐标转移到真实 B06 标量谱比；原样本如何产生该坐标与它的定量参数界仍是独立几何输入。此前 notes/proof/ratio-slicing-review.md 记录代数与端点核点。未认领/编译，无规范源或新公名。
