# SC1 验收准备与 LG1 原前提补用

本包延续第三批第九窗已有的 V1/V2→SC1→默认 Lake→LG1→SF1→C2→WPR1→WSR1→HG1→AC1→PI1→PI2→PI3 顺序。没有新数学节点、公开定理名或 canonical Lean 文件。本包所有 SC1/LG1 结论都是源码审查、原字候选及运行准备；不能据此计入新增原生验收。

## 七字节的 LG1 消费证明修补

原 `SmoothedComparisonLowGuardChecks.lean` 的第 76 行使用 `linarith only [hμδ, hδ]`。清去正分母后，目标是 (3(μδ₀)≤a₀/2)，两个被选取的事实只给 (μδ₀≤δ₀≤a₀/12)。取 (μ=1,δ₀=-1,a₀=-12) 可见这两个事实本身不足；这不是原定理的反例，因为原声明已有 `ha₀ : 0 < a₀`。

修订只在原字节偏移 4401 处插入 `, ha₀` 的 7 个 UTF-8 字节，使该调用明确使用已有正性。`SmoothedComparisonLowGuardChecks.lean.source.txt` 是完整 5235 字节候选，SHA-256 `9c4b3cfbb25cca00228e0dd22532633d430fcfac64b4815c37b549a548782ad4`。逆删这 7 字节逐字回得原 5228 字节；3192 字节冻结声明、匿名例数量、原 1 个类型查询及 7 个公理查询均保持。根与原独审分别核对了这项修补。宿主 repo 中原文件、23 个本批 Lean 源及首包 83 个冻结输入保持原字。候选尚未进入任何原生构建。

## SC1 的明确后继入口

`runtime-preparation.json` 保存 12 件完整原输入，其中现行控制器 25659 字节、SHA `60810944dd34b0d8fab6927be92532007bbfe8ed90662b065d4b6478633c81ac`，以及保留的先前草稿。现行准备策略有 94 项固定输入；首包终态和双审放行摘要仍为 null。真正的 `approved-inputs.json`、`post-terminal-approval.json`、SC1 成功记录及尝试目录均未创建。

放行须先取得首包会话 21194 的真实最终工具记录、完整报告、全部七步输出和独立的根/审查员验收。之后仅允许以下串行步骤：规范 SC1、只读文件预检、两个实际 fresh Lean 模块、公开完整查询、同体私有查询，最后才是原默认 `lake build`。在第六步全部成功后封存报告，再以同一父锁继续默认构建；默认入口核对六份原日志的字节数和 SHA 及本代控制器身份。它只构建原库根入口，不能推出 Theorem 1。

独立源图确认 SC1 的两个自有模块不依赖首包的三个自有产物。fresh 的 `CriticalEmbedding/ThirdBatch09` 必须初始为空，42 个固定外部项目模块逐项存在并与 canonical 文件同 SHA。继承锁需经另一文件描述符的冲突以及原描述符的排他状态实际核实。全部打印选项先于输入文件设置；公开查询要求 1 型/1 公理报告，私有查询保留原公开型并打印新私型，共 2 型/5 公理报告，逐个检查出现次数、顺序、完整性和标准公理。此前控制器的自有进程组清理函数保持原字。预算是每个 canonical 命令新增 Mathlib 0 项及 private upper 增量 512 MiB；这不是任何已观察到的运行成本。

## LG1 的复用与有效源码

`lg1-fixed-source-delta.json` 保存固定源码图：相对首包与 SC1 的 3905 个模块并集，LG1 使用 3899 个模块，其中 3820 个 Git blob 相同，新增 7 个项目模块、22 个 globalEmbedding 模块和 50 个 Mathlib 模块。五份本地尚缺的旧项目源码已有固定 5317e5c0 原字供方，尚未恢复到本窗 repo。

原 12 个 package lower 中，新增的 22 个 globalEmbedding 与 49 个 Mathlib 模块具备实际 trace 所声明的文件及匹配的文本 sidecar。此清单不声称重算了这些产物的 Lake hash 或验证了 Lake freshness。唯一缺项 `Mathlib.Analysis.InnerProductSpace.Positive` 在另一固定版本目录有 15 件文件，2147501 字节；根角色之外的两人逐件实际计算 SHA，并核对其固定源码。计划仅将这 15 件加入独立最低优先级只读层，不将含无效链接的整个旧目录提升。补层尚未物化，原 12 层保持不变。

后续 LG1 验证必须分别记录宿主原源码与实际有效候选，规范 Lake、fresh 及查询必须检验同一个 v2。独立查询若直接沿用宿主原消费者会错误地检验 v1。`review-records.json` 中的有效源码设计明确此风险，以及原模块路径、只读文件绑定和两种证明片段边界。查询 helper 的片段多含一个分隔 LF，1451 字节的摘要不能与候选身份票的 1450 字节片段混淆。

LG1 v2 的两份查询已另行准备并独审，完整保存于 `lg1-query-preparation.json`。原生成器只读取隔离根中的 5235 字节候选，公开查询为 1 型/1 公理，私名副本为 2 型/8 公理。移除 278 字节新增查询尾并逆改唯一匿名 token 后，逐字恢复同一 v2；尚无查询输出。

## 当前实际执行与保存内容

`native-observation.json` 是 **2026-12-07 00:11:36.417934 UTC** 的实际读数。当时唯一在途首包 21194 的规范 `Checks` 总退出仍缺席；`ScheduledChartJets` 已有实际 Built/worker exit 0，其他依赖继续。另份 `scheduled-chart-worker-event.json` 于 00:18:28.350112 UTC 从实际 worker 日志封存该具名命令的启动行及紧邻退出行，记录字节偏移 89561、两行 986 字节及其 SHA；其实际区间为 00:03:12.404151 至 00:10:09.967016、exit 0。该配对依据完整命令行，不从快照中的裸退出尾行猜测模块身份。此快照不覆盖后来终态，亦不赋予旧会话 89980 任何退出码。旧会话的两个退出状态仍为 UNKNOWN。

`previous-main-readbacks.json` 保留上一实际提交 `a4d59837b4bd74ca0a77866e6b0809201b69f471` 的根/独审完整 POST 原件。`review-records.json` 还保存 SC1/LG1、SF1/C2、WPR1/WSR1/HG1/AC1、PI1–PI3 的定点源审；除 LG1 这一行外未发现确定的新增脚本修补。源审不代替 Lean 结论。精确全局主定理、残差/forcing 的上游实现及全部依赖端到端验收仍 OPEN。
