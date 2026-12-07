# B06 单叶交给共享恢复负责人的剩余核验

**已知进展。** TB01 的 7473235767 登记一次数据展开。7473764179 记录 session 37717 真实 exit 0，根 63318 与独审 78326 各自全量复读。只读 STAGING 的 17925 个普通文件共 3137937793 B，目录 633、内部链接 13。5904603 B 成员表 Git a87a31e29edde2ead96f7b12bae32893f80f1e52，独审原票 Git 920c8ebd545052a93642c80698795e59c1f037db。这使同一官方发布的 1656 份平台源码和 6624 个所选产物已有可复用的数据副本。当前 B06 正式构建数仍为零。本次仅读既有源、台账和实际回执，没有访问 STAGING 或锁。

**TB01 的已解码成员补足 Sqrt。** 既有 9809 B 回执（Git 112783497f988eb5b7dd8203cb18485e995441a0）限定于 NB10/TB07 表格。TB01 新表的 17 条补读包含 Sqrt，所存完整 LTAR SHA256 为 c06dab97f3972146cbc35ff0b25f91516ab5dfe7720ed98b7652f9aa16203a8d，实际 .ilean 为 23330 B，SHA256 4ccd47b33083b9dcf501073718b2db63b5098fdf17eff1193485ad36e94e372c，与历史原件相等。实际两条导入依次为 ContDiff.Operations 和 Deriv.Pow，三项 .ilean 标志都为 false。TB01 的外部源码表也独立记有 Sqrt 及 Deriv.Inv 的大小和双哈，均等于历史表。Deriv.Inv 来自 TB07 的实解码记录，其两个导入和三项标志可核，所审表未提供其新 .ilean 全文件摘要。

| 2073 个外包模块的三方证据 | 已覆盖 |
| --- | ---: |
| 源码大小、Git、SHA256 和历史有序命名依赖 | 2073 |
| 从实际 .ilean 读取的有序导入与标志 | 2073 |
| 实际 .ilean 大小及 SHA256 逐件等于旧 payload | 2072 |
| 完整压缩 LTAR 的实际 SHA256 | 2073 |
| 本次对照的恢复表所给解码后 .olean 实物新 SHA256 | 0 |

TB01 原表位于 /workspace/scratch/tb01-recovery-data-20261207-plan/closure-handoff-01/。new-17-ilean-reads.jsonl 为 6435 B，Git d955b80c905d1524ae095ef292cd525f52315270，SHA256 4eb301c9ae650d3d923a163ffa69e92aaccfa2c4d1aa45f90f08f2c49e92379c。已逐字对齐该目录 manifest 的五个文件身份。完整压缩容器、16 位 depHash 与未压缩产物有不同的哈希输入。现成历史闭包保留全部 2073 个普通 .olean 预期双哈，可直接拿来核未来实际文件。

**执行域和真实首命中。** v3 源 Git 9be5a2317a2159c429270ba344e1ea1b2e7c90dc 的行 21–51、311–463、699–796 及 797 起的单次启动路径绑定旧私有 repo、原项目 repo、/workspace/scratch/ec7446f7885e/toolchain/lean-4.35.0-linux/bin 和原两把锁。其规格 Git 6632051c73503f4e517b0b69c34543fe67962b6d 仍为 DRAFT_NOT_AUTHORIZED。旧规格的状态不能由 STAGING 完成票改写。若旧域真实恢复，原锚都须在原域重核。若采用继任域，需原共享协调者登记该代唯一队列和真实锁身份，证明所有可写路径与旧活动隔离，识别两域可能共用的存储，重新审定该代的绝对路径与规格。独立 boot 证据只能排除本机持续运行的同一进程。TB01 旧 A1 结束与释锁仍未观测，本窗 35669 的终态亦未恢复。队列通行、输入就绪、实际构建应分别留票。域结论见 kernel-successor-conditional.json（3109 B，Git 9f1bb2b7e42cb88f09d1800108369c086e8ebc7c）。

1. 固定实际由 Lake 使用的可执行文件、sysroot 和有序搜索路径。比对 lean/lake 的大小与双哈、三份根控制文件、原/私有 6197 B 目标源和十个 pin。检验项目、每个包的实际构建目录与平台根之间的同名模块遮蔽，记录最终读到的首个 .olean 及路径。平台希望命中有效 sysroot 下 lib/lean/<模块路径>.{olean,olean.private,olean.server,ir}。平台源在 src/lean 下，五个 Lake 模块取 src/lean/lake/Lake/...。可用已提交的 8280 项表比对现场双哈。v3 的 facts 只把平台四项写入运行前后观察表，检查两次摘要相同；该版本没有在 preflight 自动把 6624 项逐一和后来 TB07 的发布双哈比较。实际目标 setup 只覆盖已选 importArts，校六个直接模块和已出现的每项有序路径。该 setup 不证明所有 3729 依赖都实际被加载；若出现 .ir.sig 等另列路径，须核实际引用。
2. 对外包，在真正命中的 <private repo>/.lake/packages/<pkg>/.lake/build/ 前缀逐项核历史源表的七个原产物（olean、olean.server、olean.private、ilean、ir.sig、ir、c），共 14511；另核 14511 个侧车及 2073 个 trace。逐件大小、Git 和 SHA256 作为输入，LTAR 名称不替代此比较。v3 的外部输入在开跑前要求无差异，结束后重新记录实际状态。项目配置另有 30 项记录、四个配置对（0/1/2/6）的全缺或双件已知分支及生成后 trace 语义检验。目标自身 15 件和五项可被 Lake 使用的辅助物须在开跑条件中按 v3 单列，已有 setup 可单独存证。启动阶段还须核实际日志和输出容量、inode。
3. ProofWidgets 十个 Lean 模块已经包括在外包计数中。历史图另列 26 个自定义构建输入产物共 8953504 B，即 widget/js 的 23 份 JS 和 lake.trace，以及 widget/package-lock.json.hash 与 .trace。还应从同一提交核 package.json、package-lock.json、rollup.config.js、tsconfig.json 与 widget/src 内匹配的源码，使跟踪关系确实新鲜。固定 ProofWidgets lakefile.lean 33–39 在锁文件目标过期时可先调用 npm install；54–81 的 JS 规则才检查 errorOnBuild，生效时会先报错，默认路径否则可调用 clean-install 和 run build。该选项来自固定 mathlib lakefile.lean 13–16。只复制模块或 JS 文件都不能证明此路径会复用。本交接没有运行 npm，也没有发行新 trace。
4. 单叶候选合格需原命令 lake build CriticalEmbedding.NewBatch06.SpectralRatio 自然 exit 0、真目标 Built、该目标实际编译调用、七件输出和七个侧车与非 synthetic trace 自洽。原两锁顺序、非阻塞、300 秒与收养后代直到 ECHILD 的收束逻辑均留在旧控制器；在新执行域采用同等约束需原 owner 实际绑定。只有输入表或目标缓存回放的情形不产生该构建票。此门也不支付 C2 的后续三门。

本次交接保留旧三份平台文件、两团队外包回执、全部旧控制器和运行记录原字。
