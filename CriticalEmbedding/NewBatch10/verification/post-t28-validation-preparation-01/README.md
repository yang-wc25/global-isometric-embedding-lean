# T28 后续验证准备与历史收据

T28 已在 77cf41ce1f7580bf15ce4837bc4dd9855d5ad222 发布，根协调者与独立审查者均完成实际全文读回。公开验收计数为 107。此采样点 S1 和 T29 尚未验收，主定理 Theorem 1 仍为 OPEN。

helpers-v1/v2/v3 和 helper-guides-and-reviews 保存六份原脚本、原操作说明及相应的静态审查。records 保存实际 T28 依赖收据、两份发布读回、S1 的缓存供应、冻结、启动和队列观察。供应收据记载复制 7,875 个文件共 414,527,311 字节。接收缓存文件和脚本静审均不构成 Lean 验收。先前冻结准备的失败也保留在 records 中。

S1 的活动收据仅采样一次。读取时间在对应记录的 read_utc 字段，created_utc 是运行器创建收据的时间。该快照为 WAITING_FOR_EXISTING_LOCKS，native_started=false，commands=[]。后续状态以该运行器的新收据为准。此归档本身未运行任何辅助脚本或原生命令。

handoffs 保存已有的正秩、标量 Hessian、Sard 归属及独立审查、下一消费者调查与 T29 源兼容性报告。它们保留各自历史时点的结论。本文没有变更其认领范围。

恢复文本时，将各 raw 字段按 UTF-8 编码，逐一核 bytes、git_sha 和 sha256。恢复两份 readiness JSON 时，按 readiness-index 中的 ordinal 依序连接各分片的 base64 字段，严格 Base64 解码后校验压缩流散列，再 gzip 解压并与原 JSON 长度及两种散列核对。两份原文均已与本地原始字节逐一比对。分片文件本身仅含 ASCII，单件不超过 150,000 字节。包内无二进制编译产物。
