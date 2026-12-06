# C07 依赖工作树与实际模块来源

检查时间 UTC 2026-12-06T21:57:47.268328+00:00。R4/R6 的 producer strict 各自返回 0，其共同的 1012 字节原始日志为 Git `4009a383364041691e7db09ffee9af5ff0278da7`。该日志逐个列出下表九个包。根 `lake-manifest.json` 为 `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`，工具链 Lean 4.35.0。

Lake 的 `Lake/Load/Materialize.lean:106` 调用 `GitRepo.hasDiff`；`Lake/Util/Git.lean:216` 使用 `git diff --exit-code HEAD`。九个包的工作目录是 `/workspace/shared/critical-mathlib-56a00585/packages/<包>`。每个视图把顶级源文件、目录和 Git 元数据用符号链接接到 `/workspace/scratch/6c2fc578a50e/critical-lean/.lake/packages/<包>`，另有自己的构建目录。从视图看，Git 将普通文件转符号链接记作 T，并将链接目录中的已跟踪路径记作 D。这些 D/T 直接触发 Lake 警告。Git 的完整状态另列出构建产物和目录链接为未跟踪；未跟踪文件本身不会触发上述 `git diff`。九个视图的 `.gitignore` 也是顶级链接，Git 状态枚举时对其报告 ELOOP；从操作系统逐层解析能读到真实 checkout 的普通文件。

| 包 | 固定提交前缀 | 视图 D/T | 视图未跟踪（构建目录内） | 对齐固定 Git blob 的全部 Lean 文件 | 这批导入模块 |
|---|---|---:|---:|---:|---:|
| globalEmbedding | `3f5c2a6bc0c9` | 0/0 | 0（0） | 3784 | 68 |
| mathlib | `56a005855ea1` | 9380/17 | 51871（51855） | 9220 | 3371 |
| plausible | `dfa4f38190d0` | 27/8 | 199（195） | 28 | 13 |
| LeanSearchClient | `d6b4c7be5be7` | 7/8 | 64（60） | 8 | 4 |
| importGraph | `a41f0e9a4dea` | 94/11 | 530（525） | 86 | 35 |
| proofwidgets | `df72b022e558` | 103/8 | 202（195） | 46 | 13 |
| aesop | `4a174c490d87` | 251/7 | 1984（1980） | 250 | 132 |
| Qq | `dce0ad79c486` | 28/7 | 214（210） | 28 | 14 |
| batteries | `66e469188fe0` | 291/9 | 1122（1114） | 271 | 73 |
| Cli | `c24fe6078c63` | 5/7 | 4（0） | 5 | 0 |

`globalEmbedding` 是对照，直接取自 ec7446 的工作树，没有上述警告。十个包的视图和真实 checkout 的 HEAD 均等于各自 manifest pin，真实 checkout 的 `git --no-optional-locks status --porcelain=v1 --untracked-files=all` 均为空。按 pin 的 `git ls-tree` 路径通过**实际供 Lake 使用的视图**读取工作文件，对十个包共 13,726 个已跟踪 Lean 源逐字重算 Git blob，并检查根层 lakefile、manifest、toolchain 等 30 条配置路径记录（lakefile.lean 也纳入 Lean 源计数）。全部相等。实际 checkout 的非构建、非供应商源码目录没有额外 .lean 文件；视图的源码顶级项都解析到相应真实 checkout 项。

从本窗 ThirdBatch07 的 32 个顶层 Lean 源静态递归展开，得到 3,723 个外部包模块、64 个本项目模块和 211 个工具链模块入口，合计 3,998 个名字。逐项检查外部模块的固定 Git 源和配置中的源码搜索根，全数匹配，无同名不同来源的 .lean。按本窗现存 native 原始日志中记录的 11 个 LEAN_PATH 目录，加上工具链自身 lib/lean 查验同名 .olean，各外部模块恰有一个可解析的提供目录，均属预期包，没有遮蔽本项目或上述工具链入口的外部 .olean。Cli 的导入数为零，其固定源仍已核对。

.olean 属于构建产物。mathlib 在视图中兼有普通构建文件与指向共享缓存的链接。上述检查覆盖源内容、模块路径和本次读取状态；没有对缓存对象做全量洁净重建或独立二进制溯源，也不把本次读取扩充为过去每一瞬间的不可变性证明。各命令的实际退出和公理查询仍各依自己的原始日志。检查期间未运行 Lake、Lean 或 Git 更新命令，未改共享依赖及构建锁。

逐包完整提交、状态计数、非构建类未跟踪路径、搜索路径与逐类异常列表见同目录 `c07-lake-dependency-view-audit.json`，Git `1d93139a2d0b67a3ac31738172a47434e5887900`。
