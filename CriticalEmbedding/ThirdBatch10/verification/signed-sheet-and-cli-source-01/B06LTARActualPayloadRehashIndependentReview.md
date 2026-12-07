# 两个 LTAR 普通哈希记录与 Lake 实际二进制重算的独审

核对 B06LTARActualPayloadRehashReview.md，4760 B，Git d3875288f51f2f2fc10b1a7abed9430935943c35，SHA-256 fb3af0c52bca82c50072bd29a771bc29096fccdf44d0f5ed48bbb38eb2cfc823。重新读取固定 leangz ltar.rs（edf88b33）、固定 Mathlib Cache/IO.lean（5565fd2c）、固定 Lake Trace.lean（de10607e），并核本地同一 Lean 提交的 Common.lean（da81feca）、Module.lean（2c82aefd）与 B06 v3 控制器（9be5a231）。

两份纯数字侧车分别为 0195716609731108、0052969465956927。ltar.rs:19、871–877 将满足长度条件且可解析为十进制 u64 的文本记录为 tag 2，583–587 用普通十进制显示写回。数值保存而前导零丢失；Trace.lean:139–156 的 Hash.load? 要求恰好 16 字节十六进制，故 15、14 字节均读为 none。二者 .olean.private 却由模块解码的实际缓冲区分段产生。对照归档 SHA 与旧二进制 141912 B、88688 B 的期望身份，只能约束各自对象。已有 trace/文件可使原生解包跳过，Mathlib unpackCache 也有自己的跳过条件和 --delete-corrupted 行为。不能从 hash 文字的补零推出二进制吻合或实际解包退出。

Common:376–409 直接算写 cacheFileHash，fetchFileHash 在信任且成功解析旧值时返回，否则从实际文件求哈希再写 hash.toString。Module:901–918 的 computeArtifacts 只在 isModule 时将 .olean.private 交 computeArtifact，且 text=false。验证实际走此路还须有调用回执。例如缓存不可写、replayIfUpToDate' 返回最新时，若其余产物在位，则直接 computeArtifacts；若缺，只有 hash 匹配走 unpack，mtime-only 则重建，均须成功后才会继续。buildLean 成功另有 clearOutputHashes 再 computeArtifacts 的路径。cacheOutputHashes 是可显式调用的另一个出口，单独存在不代表执行。恢复时应同时保留原短文本、trace 描述符、同一路径实际二进制三身份与 16 字节重算结果。B06 v3 第 440–450、842–843 行先查每份侧车，875 行才 spawn；该次目标构建不能回头满足自己的前检。

独立实读 7474301099 原正文 20122 B，Git 7589bd915f59b6bc78bc1a1396fec3f9cdd14b32。该公告只登记 host 能力检查，在公告内没有实际终态或新队列激活；后续状态须另据新的回执计数。本审是固定源码与旧数据核验。未解包、写侧车、进入 STAGING 或运行 Lean、Lake、npm。
