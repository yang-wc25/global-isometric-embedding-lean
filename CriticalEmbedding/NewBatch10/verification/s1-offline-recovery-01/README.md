# S1 执行环境断连后的恢复记录与有限校正交接

本目录保存 1c81c436 发布的两份实际 POST、API 原始响应、执行服务断连事实及后续只读数学审查。所有已验收公开声明仍为 107；T28 已验收，S1、T29 未验收，原 Theorem 1 端到端仍为 OPEN。本包不增加 Lean 声明、认领或原生执行。

## 实际已核的发布

[root-cloud-actual-post.json](root-cloud-actual-post.json)来自原固定提交的完整 GET，在可用的 V8 环境中另行完成全部文件和目录树重算。[independent-actual-post.json](independent-actual-post.json)是独立 fresh GET 后交回的 1857 字节原票，无末 LF。两者核对同一个 [1c81c436 提交](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/1c81c4366b9fa1595f0370048f72fdffa2453ac4)：19 个文件、174221 字节，原 957 叶不变，仅 19 新增；父子 124/125 个目录位置、根其余 12 项及 CriticalEmbedding 其余 29 项均已核算。

原本地 POST 调用 38046 未取得退出或落盘结果，不能以云端另行完成的核验改写该调用的历史。散列算法保存为 [函数体原文](root-cloud-hash-function-body.txt)，它是交给 JavaScript Function 的函数体；其中末尾 return 并非独立模块入口。空字符串与 abc 的标准 SHA-1/SHA-256 向量及 19 份预先冻结身份都实际核过。[API 响应](handoff-publication-api-responses.json)保留一次实际 CAS 和即时 ref 读取。

## S1 的真实状态与恢复顺序

[runtime-interruption.json](runtime-interruption.json)保留三个原会话的实际恢复错误。执行器先报告 reconnecting，随后 offline；平台曾列原会话 exited，再将会话表清空。没有取得 Lean 或 wrapper 退出码。最后成功读取的 S1 收据是 WAITING_FOR_EXISTING_LOCKS、native_started=false、commands=[]。服务断连不证明共享锁释放，也不证明原计算成功或失败。

原入口可用后，应先读原收据和输出，核对冻结的 93 路径、实际包 pins 和原锁身份，并查清原计算状态。按查得的证据决定原串行序列的续行；若需另立恢复轮次，保留原轮及真实中断，使用新的输出标识。S1 真正通过全部门并完成内容/公理审查后，才推进 T29。当前未重排或启动后继。

[unavailable-local-records.json](unavailable-local-records.json)分别列出尚不可读的两个旧数学原件、未确认落盘的 root 本地 POST，以及本来只存在于云端的独审票。旧原件不能以新写的等价文字替代。

## 有限校正的数学交接

[有限阶复用审查](finite-correction-reuse-audit-01.md)与[首块物理尺度审查](finite-correction-initial-scale-audit-01.md)是在环境离线后通过原三个直属交回的完整新稿，分别按作者提供的 UTF-8 长度、Git blob 和 SHA-256 核对后收录。阅读时同时使用[独审补记](finite-correction-independent-supplement-01.json)，对已验收源码、已登记合同及未完成验证的候选保持区分。

所需顺序是先规定有限正规化类和校正的共同阈值，再选工程参数；选定终端幅度之后，H2 只选一个实际水平图，随后通过缩小绝对半径控制它的有限正阶慢导数。每个已完成安装各自有一个阈值不能替代前述共同阈值。原 I02a/H6 的真实原宽表与原 Q04 的统一有限响应仍须实际交付。此处没有发现满足原假设的反例，也没有把接口分析计为 Lean 验证。
