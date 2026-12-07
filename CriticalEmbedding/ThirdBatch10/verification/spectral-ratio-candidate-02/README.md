# C2 候选 02：保持原头的严格检查修订

本目录保存已有 TB10.N01.C2 的新候选和审查记录。精确 Theorem 1 尚未闭合；本目录没有新 Lean 运行或验收。原 C2 已在提交 `30daa3f4b210b2d951bbcfdd97e281a029ebb6c2` 冻结无体头，本次仍为同一匿名消费者，不新增公开名字。

## 实际改动

原4519B源码和5625B查询完整保存在早前 `verification/candidate-snapshot-01/sources.json`，它们和原17门输入保持历史身份。本次源为4510B，私验为5616B；二者只有相同两处唯一字串替换：原第44行把 `field_simp` 与 `ring` 分行，原第68行仅保留 `field_simp`。按固定版本实现，前者剩余加法次序由 `ring` 处理，后者清分母后为反身式；`<;>` 在至多一个目标时可能触发 unused-tactic 警告。这里没有旧稿的实际报错日志，也没有新稿的运行成功记录。

`root-observation.json` 保留两对完整替换及逆变换、源/查询/冻结头的 Git 与SHA256、字节剥离区间。新源剥体准确恢复878B旧头；从查询剥离仪器并还原私名准确恢复整个新源。私验仍包含一个独立宇宙的完整类型约束和四条公理请求：私有同体重演、N01、B06平方公式与B06谱隙。这些请求尚无实际输出。

## 数学边界与复用

`C2MathematicalReview.md` 给出实际 R(v)=((v+sqrt(v²+4))/2)² 的导数与统一下界。原头要求 u 在积空间联合可测，并对每个 y∈B、t∈Icc lo hi 要求 |u(y,t)|≤U 和 |deriv (s↦u(y,s)) t|≥α>0；因此同一复合函数的切片导数绝对值至少为 α/(1+U)^3。任意横向测度、空盒、退化区间、无限质量的语义均保留。更一般物理 b,d 的归一化和整窗横截条件由使用方提供。

`C2SingleLeafPrerequisiteReview.json` 与 `C2ReuseAndNativeContract.md` 核对九个项目源共43248B，其中八个是固定29351提交现有源码，最后一个是本候选。此闭包总4455个源码模块，只需B06.SpectralRatio一个B06叶；不需要其他四个B06、N02或209增量。环境恢复后须核实实际输入，单独从精确6197B源码重建B06叶，保留真实编译/trace/输出，再依次执行：

1. `lake build CriticalEmbedding.ThirdBatch10.SpectralRatioMeasureCheck`
2. `lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/ThirdBatch10/SpectralRatioMeasureCheck.lean`
3. `lake env lean -j 1 -R ../notes/audit ../notes/audit/RatioNativeVerification.lean`

这是未来独立V2上下文的逻辑合同，没有新现场目录、运行器最终绑定或队列。原V1第7–9门、其他旧门和两次默认build仍保留各自未运行状态。B06旧43件供件继续待核，N02单模块暂存没有执行；历史私有输出不表示本次仍存在。

## 相邻 C4 静审

同次提交只新增 `../../reviews/physical-law-raw-measurability.md` 与 `../../reviews/physical-law-discontinuity-example.md`，C4的3724B源码、5965B查询和1271B头不改。原始谱比在分母零点不必连续，但固定Mathlib提供全域可测除法。C4先证明raw可测并支付其点态闭切片地板，然后用同一源测度上的AE Gram身份转移到物理比值；没有把AE等式当作环境芽，也没有额外假设H可测。

矩阵样例给raw(0)=0而正侧raw(e)=(1+sqrt(1+e))²/e；该族不满足C4的AE对称前提，不能作为C4或论文反例。两份C4审票的早期措辞以完整唯一逆变换保存于root观察，原数学断言保持。

## 历史与未付验收

`preceding-legacy-publication-originals.json` 保存29351发布的11份完整PRE/POST原票，共60326B，包括前四个未发布候选和最终父树校验。原Issue1评论7470143954全文47187B已实际GET读回相同。新目录准备时没有任何新的运行回执可报告。

既有subgraph只在C2和C4各加一个版本/审查指针，原全部字段、依赖边和native_results不改；两个完整文字插入都可逆回33834B原图。README只追加。原执行器只读pwd在CreateProcess阶段返回HTTP502。本窗仍2个已接受公名、4个已接受匿名消费者；C2 V2、C4及C5未付门和端到端Theorem1继续OPEN。
