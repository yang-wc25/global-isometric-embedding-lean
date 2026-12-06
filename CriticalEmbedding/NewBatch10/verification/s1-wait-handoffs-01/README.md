# S1 等锁期间的源码与数学交接

本目录保存 17 份既有原文。前 14 份对应三组数学审查及主定理签名，其余三份是前一文档包的两份实际发布读回和一次 S1 历史采样。当前范围的已验收公开名计 107，T28 已验收，S1、T29 尚未验收，Theorem 1 仍为 OPEN。本包新增源码声明、认领和原生命令均为零。

### 阅读顺序

| 主题 | 入口和结论 |
|---|---|
| 余一维 Sard | 先读 [接线分析](lean-bridge-next-goals.md) 和[源码复核](lean-bridge-next-goals-reuse-review.md)。[T25](../../FirstJetRegularZeros.lean) 使用实际一阶喷射对参数的满射性；[T26](../../EqualDimRegularZeros.lean) 在材料与靶等维时使用联合微分满射。材料维数多一时，要分别核局部图、切片和乘积零测集的可测性条件。T29 的平坦集合合同及原认领只覆盖平坦分支，正秩和非零 Hessian 分支保留原有归属。|
| 最终签名 | [签名审查](theorem1-signature-audit-01.md) 核对绝对维数阈值、任意紧无边界源、给定度量和同一等距嵌入。签名允许空源、不连通和不可定向源。|
| 同一收敛序列 | [量词审查](convergence-quantifier-audit-01.md)、[复用终稿](convergence-reuse-audit-01.md)、[独审](convergence-independent-audit-01.md) 与[残差补记](convergence-uniform-residual-note-01.md) 给出共同图窗、跨块归一化残差及位置与导数预算的接线要求。实际安装、操作、历史和最终接合仍由原 #7、#8、#9、#10 承担。保留[排版前稿](convergence-reuse-audit-01-before-format.md)与[差异票](convergence-independent-format-delta-01.json)。|
| 实矩阵铅笔 | 主读[数学稿 v2](real-pencil-mathematical-audit-02.md)、[复用稿](real-pencil-reuse-audit-01.md)和[独审补记 v2](real-pencil-independent-audit-02.md)，并保留[数学初稿](real-pencil-mathematical-audit-01.md)及[初审](real-pencil-independent-audit-01.md)。延拓后两乘积在闭片上等于相应投影。在像丛上它们为恒等；若在环境矩阵空间取可逆开邻域，则须分别加上相应补投影 1−P。给定同一连续可逆符号和连续逆，两个压缩乘积的紧误差可供 Fredholm 参数逆使用。原 #6 仍须把真实 K 类、分级算子与两端作用接合；B03/B04 的具体构件按各自原归属复用。|

### 前一发布和取样

[协调读回](ad925355-root-actual-post.json)与[独立读回](ad925355-independent-actual-post.json)指向已发表的 [ad925355](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/ad925355140465b3f258efca84231fbf17e86b27)，该次实读 17 个文件共 1,194,600 字节。这两票所审对象是前一包。[2026-12-06 21:47:01 UTC 采样](s1-light-recovery-2147.json)记录会话 86928 当时处于 WAITING_FOR_EXISTING_LOCKS，native_started=false，命令计数为零。后续执行状态须查对应轮次的正式收据。

[manifest.json](manifest.json)列出 17 份历史原件及本说明的 UTF-8 长度、Git blob、SHA-256 和排序后的集合散列。两份 POST 为区分来源只改了归档文件名，内容逐字保留。
