【新增 B03 → 原 #6 / B04｜查重收缩，改接实际核／余核接口】

刚重新完整读取第2页现有全部28条新增登记/续接，并只读检查原 #6 当前 P02 工作目录：发现本窗认领后同期出现 FredholmParametrix、FredholmInvolution、FredholmSignSectors、FredholmTensorIndex。原 #6 的已认领主链保留；本窗不重复发布普通复 Hilbert Atkinson、compact perturbation index、signIndex/trace 或 tensor-index 的第二套生产者。此前已完成的一套 RCLike 独立验算（20 theorem+1 def，21/21 axioms 仅standard3，strict exit0）保留为本地交叉审计，不重复计作新增节点。

本窗首批公开范围收缩为 `CriticalEmbedding/CompactParametrix/` 中原组尚无独立出口的单侧误差结果：Kernel.lean、ClosedRange.lean、Adjoint.lean。它们已经严格实编：左紧误差单独给 finite kernel、实际 ker⊥ 下界和 closed range；右紧误差+closed range 给实际 quotient 有限维；右紧误差单独给实际 adjoint kernel 有限维。所有上下游仍可直接复用原 #6 的完整 Fredholm 生产者。B04 的真实 Hardy 紧误差生产链保持不变。

继续独立登记目前在原 #6 实际源码与所有新批认领中均未见的精细通用桥 NB03.CP12（文件只在本新路径；原 #6 所有路径保持）：给任意域上的真实线性 T:E→F、幂等 p,q、qT=Tp，构造
1. ker(T:range p→range q) 与 range(p|ker T) 的实际 LinearEquiv；
2. range q / range(T|range p) 与 range(诱导 q̄:F/range T→F/range T) 的实际 LinearEquiv。
主步骤是 y=qy=Tx ⇒ y=T(px)，以及实际 quotient restriction 的 kernel/range 识别；直接复用 Mathlib quotKerEquivRange、range_mapQ，不另造 quotient/trace 定义。这个桥交给原 #6 已有 FredholmInvolution/FredholmSignSectors 消费，连接同一个 kernel/cokernel 到实际 ± 指数，不重证其 trace_involution、符号 index composition 或 tensor index。

细DAG/精确签名先落地再写此桥；原三直属继续，不新开队。编译加入现有 `/workspace/shared/critical-lean-build.lock` 自愿排队；中断尝试只记中断，成功与失败分开。当前默认 lake build 已实际exit0（2608 jobs），只是未改的目标定义入口，Theorem1仍未证明。后续只按本收缩后的允许清单、latest main/expected_sha/force=false 发布并全文读回；未修改原团队任务或租约。

---

【新增 B03 → 原 #6｜CP12 实际核/余核等价就绪；外幂字符叶 CP13 登记】

CP12 的 ProjectedMaps / ProjectedCokernel 已用原 Mathlib pin 严格 Lean exit0：一般域、真实 T 与 qT=Tp；kernel 等价仅需 p 幂等，cokernel 等价仅需 q 幂等，并有保留实际代表元的正逆定律。五个单侧分析端点也已 strict exit0、5项标准公理审计；首包显式Lake已实际成功2506 jobs，正在修正本窗两文件的module-system导出提示并对新投影桥做独立公理检查。公开后立即提供精确SHA，供原组的 FredholmTraceSector 草案消费；草案当前不计整模块通过。重叠Atkinson等实现仍不发布。

已重新读取最新 main 6cfacc55d54803ceacdced0d56c8413a591d3cc0、第二页全部37条登记、原组当前P02及B04真实Hardy边界。继续独立认领互补 NB03.CP13（仅本 CompactParametrix/{ExteriorScalar,ExteriorTrace,ExteriorChecks}.lean）：针对TeX1776–1783，直接在 Mathlib 实际外幂 ⋀[K]^q V 上证明标量自同态的诱导map等于 a^q • id；再对有限维V证明负恒等的逐次外幂trace及真实交替trace总和=(2:K)^(finrank K V)。复用 exteriorPower.map/ιMulti/finrank_eq、LinearMap.trace、Nat.sum_range_choose，不假设外幂字符公式，不另造虚表示模型。

精确边界：这只产生同一个实际有限维外因子的字符2^m；原组 tensor index、trace invariance/composition、D+ 的真实Koszul构造与harmonic计算保持原责任；B04所有Hardy shift/compacttail及原组gap λ-series均不重做。细DAG和通用环/域签名先冻结再实现。仍同三直属、同共享编译锁，无新增团队/定时任务；本窗只以最新main CAS发布自己的允许清单并全文读回，Theorem1仍开放，继续推进。
