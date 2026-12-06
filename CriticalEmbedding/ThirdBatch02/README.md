# 第三批 #2：参考构造的实际支撑证明

本目录细化既有 Reference 的 L54–55（H2 初始余量）和 L19（局部法向管输入），不替换公共依赖图或原团队路径。阶段一接口先在 `34822eeb462788a74a02e92d8ad2588740d13d11` 发布并完成 8/8 文件读回，随后才实现证明。认领见 Issue #1 的 `7460553587`。仅使用原三个指定直属；根统一执行编译和远端写入。

## 已经实际核验的公开定理

`ContractionReserve/Physical.lean` 的 `contracted_horizontal_metric_reserve` 从同一光滑 Fhat 的实际诱导度量误差和独立光滑对称 debit H，构造真实正度量 t=g′−H。对同一缩放 P=(1−(1+C+L)A²)Fhat，得到光滑性、逐点微分单射、完整双线性 Gram 缩放式，以及 A²g′≤t−Γ(P)≤(2(1+C+L)+C+L)A²g′ 和 Γ(P)≥g′/8。这里只证明浸入，不把水平映射 P 宣称为位置单射。输入 Fhat 的存在仍是上游义务。

`NormalTube/OffsetChord.lean` 的 `exists_local_normal_offset_chord_lower` 从同一 C² 映射在中心的单射微分，构造 r,c>0 和共同邻域，使 x,y 的实际法空间中 v,w 满足 ‖v‖≤r 时，有 c‖x−y‖≤‖(f x+v)−(f y+w)‖。第二个偏移 w 无大小限制。证明复用 B10 的局部弦切向强制性；输入仅对基空间要求有限维，对目标不添加完备性。它不是完整全局法管、压出或交点计数定理。

`Checks.lean` 包含两个完整类型的匿名消费者、一个从偏移相等推得基点及偏移相同的匿名消费者，以及两项精确名称的类型和公理查询。完整冻结类型在 `INTERFACES.md`，实现没有改变它们。

## 实际原生验收

固定 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）、Lake 5.0.0 和现有十个精确包版本；不修改 lakefile、manifest 或根入口。全部重型原生步骤通过同一 `/workspace/shared/critical-lean-build.lock` 串行。`Verification/run_native.py` 保存每条命令、时间、退出码、原始 stdout/stderr、输入快照及 SHA-256。attempt05 是本包最终本地验收：

| 实际命令 | 退出码 | 范围 |
| --- | ---: | --- |
| `lake --no-cache build CriticalEmbedding.ThirdBatch02.Checks CriticalEmbedding` | 0 | 2638 jobs，显式本包与根目标 |
| `lake --no-cache build` | 0 | 2608 jobs，仓库默认目标 |
| `lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch02/ContractionReserve/Physical.lean` | 0 | 独立严格源检查 |
| `lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch02/NormalTube/OffsetChord.lean` | 0 | 独立严格源检查 |
| `lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch02/Checks.lean` | 0 | 完整类型、匿名消费与公理 |

两个公开定理的实际 `#print axioms` 均且仅列出 `propext`、`Classical.choice`、`Quot.sound`。三份最终源不含 sorry/admit/自定义公理。12 个实际项目输入在验收前后逐字一致。两份 Lake 原始日志保留旧依赖的 module 迁移警告；三份本窗源各自通过严格检查，不声称全依赖零警告。独审完整复算日志/源哈希、核对公名/类型及未完成边界，见 `Verification/independent-01.md`。

失败记录完整保留：attempt01 在创建 Lean 进程前发生根目录路径错误；attempt02 H2 的 API 应用报错；attempt03 H2 已过、法向叶的隐式参数应用报错；attempt04 两生产者严格通过；attempt05 才是五项完整通过。失败 attempt03 中 Lean 错误恢复产生的 sorryAx 不是可接受证明，未计入成功验收。`Verification/attempt*/inputs/` 是历史输入快照，不是额外生产模块。

## 依赖与未完成义务

直接导入沿用 `Reference/MetricReserve.lean`、`NewBatch10/LocalImmersionCoercivity.lean` 及固定 Mathlib。原 Reference/Foundations 类型、JanetCartan/parallelizable/globalEmbedding/SphereEversion 的既有版本与复用限制均不变。发布前将上述实际导入和公共配置逐 Git blob 与当时最新 main 核对；其他路径通过以最新 tree 为基的增量提交保留。

Theorem 1 仍为 OPEN。根 `CriticalEmbedding.lean` 目前只导入目标命题定义，因此默认 build 成功不是主定理证明。原 H1 的实际同序列生产、其 C¹ 极限的光滑近似与相对度量控制、完整 H2 有限 corrugation 和任意 η 精度、全局法向压出/计数，以及上层安装和极限合龙均不能由本包的两个局部定理直接代替。纸面 C¹ 反例仅说明法向偏移估计不能降低为 C¹ 前提；原文这里使用光滑映射，未发现据此推翻主定理的反例。

后续继续在既有认领表中先核重叠、冻结新的精确头和小依赖图，再推进 H2 上游桥接。源码发布使用最新 main 的 expected_sha、force=false，发布后完整读取不可变提交中的路径与内容；远端实际结果由后续独立回执记录，不预先写入成功声明。

## 主线接续：C02-VI

ProjectedImmersion/Local.lean 的实际速度族投影定理已完成2778jobs生产者构建、严格实际投影消费者和2851jobs旧新Checks/根组合构建；精确公理为标准三项。见 ProjectedImmersion/RELEASE.md。紧正定类统一字典C02-DK及真实缓冲相位C02-BD仍按各自PLAN推进，尚不能当作已验证的输入。G3和通用C¹卷积候选按主线优先指令暂停，未登记或发布其Lean。
