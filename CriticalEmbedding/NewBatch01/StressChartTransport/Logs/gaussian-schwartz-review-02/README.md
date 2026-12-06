# Gaussian / Hermite / Schwartz 实际桥接复核（新增 B01）

[HANDOFF.md](HANDOFF.md) 给原 #8 Q01.04d–g / Q01.05a–h 的完整数学证明交接。原三直属已逐字审阅同一最终正文；实际物理对象和 Lean 集成仍归原 owner。本目录只记录数学和固定版本接口，不增加已证明定理或编译计数。

本次新增内容：

- 实际 Gaussian 测度、同一 √(2m) 缩放评价，以及 Rodrigues/全线 IBP 的非循环正交证明。
- 直接用正负部分的有限正测度、方向矩与 charFunDual 唯一性证明零正交补。
- 显式 L_j=j+⌈3n/4⌉+1、J(s)=2s+⌊n/2⌋+1；由可求和导数级数直接构造 SchwartzMap。
- 同一物理两行中的 Zᵀ、trace shift、两次模态旋转及不能提前复剪切的可检算边界例。
- 同一除数、同一 primitive 的 N−1/N/N+1 截断，以及每个输出阶仅一份 h^(-η) 损失。

[SOURCE_EVIDENCE.json](SOURCE_EVIDENCE.json) 保存 37 份固定 Mathlib 源码、11 份项目/协调源码及论文的完整取回哈希，注明只是选定声明的复用核查、并非完整导入闭包。它也保存最新外窗 B10 增量的 root/独审读回记录。[REVIEW.json](REVIEW.json) 保存原三直属实际发回的最终审查消息及 v1→v2 修订事项。[STATUS.json](STATUS.json) 列实际执行零计数、AH39 四未编状态和原有开放生产者。

两个 previous-6f06-postpublication 文件是上一提交 6f06d59f61eda1506c36e9dda9ea482a30c4727d 的真实发布后收据，本次原字节携带。它们不是本次尚未发生的发布后核验。MANIFEST.json 列除自身外七件文件的字节与双哈希；自身身份记录在外层 packet/实际提交核验中。

写入范围仅本窗既有 Logs；无新 claim、公名或 Lean 正文，不改旧文件/他组路径、Lake 或目标签名。Theorem 1 OPEN；原执行环境未恢复，本次没有 Lean/Lake/type/axiom 成功或失败退出码。归档后继续原三直属攻坚，不以本里程碑停止。
