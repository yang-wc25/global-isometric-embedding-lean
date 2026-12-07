# J6d/J6e 冻结文本的直接编译输入

这四份 Lean 文本是固定提交 `578d98158f9b5f44f0f988e6629f83428048e28c` 中 `verification/candidate-snapshot-01/sources.json` 的既有成员；只改变载体，不修改一字源码或查询，不新增声明、认领或数学前提。尚无本包原生编译验收。精确 Theorem 1 仍 OPEN，本窗已有接受数仍是 2 个公共定理和 4 个匿名消费者。

| 节点 | 源码 | 同体私有查询 | 合计 |
|---|---|---|---:|
| J6d | IntegerCarrierSegmentCheck.lean.txt (3169 B) | CarrierSegmentNativeVerification.lean.txt (4316 B) | 7485 B |
| J6e | IntegerCarrierQuadraticCheck.lean.txt (3127 B) | CarrierQuadraticNativeVerification.lean.txt (4146 B) | 7273 B |

`source-map.json` 给出原 JSON 的固定身份、每个唯一 member key、全部字节/Git/SHA、规范模块及冻结头的精确恢复区间。根与原独审各自新取原62520B JSON、94028B旧17门及957/869B头后，逐字核对四份输出14758B。两证明体2212/2258B在相应查询中原样各出现一次；查询保留各自的一项完整宇宙类型标注和原实名公理请求；这种类型标注不另算一个逐参数重应用的 example。

`TB10FrozenCandidateNativeRequestRoster.json` 是原作者整理的七节点来源与执行计划，42,289B原字保留。它的“未请求/未执行”是制作当时的状态，不是此目录发布后的队列状态。原旧17门和新C2 V2三门分别记账；C5真实依赖必须可导入后再处理A1。普通files编译、规范目标build、严格warningAsError检查、独立全型/公理以及默认lake build各有各的实际回执。

现有Issue2支持将本目录的规范源overlay至对应 `CriticalEmbedding/ThirdBatch10/*.lean`，并读取独立查询。严格命令参数须由实际argv证明。不得把整个JSON当Lean，不得依赖上次任务未清理的覆盖或产物。只使用仓库已公布的现有编译队列，不创建新服务、团队、分支、锁或定时唤醒。

本包以前的审查发布是8cd29cf，四份实际PRE/POST原票和完整公告已读回至[Issue1 #7474993947](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7474993947)；本目录不回写旧收据。B06与C2的后续结果仍按各自请求的新原始artifact核验。本包源码可由公开字段直接消费，但它不宣称任一严格门已经通过。
