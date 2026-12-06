# N02 第一次实际编译及第一次修订独审

按 `logs/n02-author-01-failed-snapshot` 的独立副本复核。快照所列 23 份输入的字节数、Git blob 和 SHA-256 全部等于实际运行回执中的编译前后两表。10 个依赖各有固定 HEAD 且此次回执中 `tracked_clean=true`。缓存与构建两个独立原日志也分别重算了完整正文的三个摘要。

首轮于 17:37:58 UTC 排队，18:35:16 获锁，18:35:17 开始。缓存 18:35:29 正常退出，拉取并解压 12 件。针对 `CriticalEmbedding.ThirdBatch10.IntegerCarrierChecks` 的 Lake 构建随即启动，18:35:47 以 1 退出。实际失败节点为依赖 `IntegerCarrierJets`，没有该轮的成功消费者或独立公理结果。目标构建日志为 4731 字节，Git `4cf29c402d80afb80e3b6d629c820a243103dbda`，SHA-256 `1cf219fbe6ae63b2082fe02e7535645defd55f102eafd32569dbaf73fd2e31e0`。

六个诊断集中于两个原因。原第 24、26 行的常数标量作用施加在整个函数上，化简留在 `HasFDerivAt` 的函数参数外，未与目标逐点乘法达成匹配。第 82、85、88、93 行把 `1 ≤ ↑(k+1)` 传给需要 `↑(k+1) ≠ 0` 的 `ContDiffAt.differentiableAt`。

与快照的 5865 字节生产者逐行比较，修订稿只改三处。固定 mathlib `FDeriv/Mul.lean:353` 的 `HasFDerivAt.const_mul` 直接产生函数 `fun z => c * a z` 和导数 `c • a'`。第 24 行以同一个复常数 I 实例化它。第 26 行取复常数 ↑w，然后仅按 `Complex.ofReal_mul` 化简目标。共同的阶数假设改成有限阶 k+1 非零，供后面四个调用使用。实际新文件为 5752 字节，Git `a37c7b0978e710ce6af9c4ce8e98c7d459ec9cb0`，SHA-256 `d779be772f2907128d3c0c4a57ab3958b24b53ed5ab67fc154bc8e14d8648ea8`。899 字节的公开头逐字复原，未检出占位证明或新公理。修订后在首次运行的 23 项与现场同路径之间，唯有生产者发生变化。修订稿需要独立的后续运行编号及回执。
