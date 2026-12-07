# B06 后继执行域和首命中交接独审

完整实读 6331 B 交接稿 B06SuccessorDomainFirstHitHandoff.md，Git b44389b02d0bdb0434af10b6ebfd482f335c5a59，SHA-256 d1102732d90950f672aaba53cc03f224f89b2b065ea59ece3b7d4fa10126c530。此前 NB10/TB07 双方来源的 9809 B 原回执及 1740 B 独审保持原字；本票另计 TB01 来源。

逐项核 TB01 closure-handoff 清单。其 6435 B 的 17 行 ILEAN 表（Git d955b80c905d1524ae095ef292cd525f52315270）中，Sqrt 的实际 ILEAN 为 23330 B、SHA-256 4ccd47b33083b9dcf501073718b2db63b5098fdf17eff1193485ad36e94e372c；完整 LTAR SHA-256 c06dab97f3972146cbc35ff0b25f91516ab5dfe7720ed98b7652f9aa16203a8d。ContDiff.Operations、Deriv.Pow 顺序和两个 false/false/false 与固定源码的两条 public import 相符，原始 ILEAN 大小及 SHA 与历史同。三团队合计 2073 个外包的源身份和命名依赖均有对照、2073 个实际 ILEAN 有序结构、2072 个个体 ILEAN 的大小及 SHA 与历史相同、2073 个完整 LTAR SHA；所审表中的新解压 .olean 个体 SHA 为零。Deriv.Inv 仍只有新结构和 LTAR 身份。

另 fresh GET Issue 7473764179 全 7194 B，读 TB01 保全的展开/独审记录和条件化后继执行域票。成员元数据 gzip 在 TB01 的归档副本解出 5904603 B，Git a87a31e29edde2ead96f7b12bae32893f80f1e52。独立将 8280 个所选路径逐项与这份成员表配对，均为普通文件，记录的大小、Git 与 SHA 全同，合 1488936827 B。全表为 17925 个普通文件、633 目录、13 内部链接；Issue 记实作者与独审各自全量读取。这里比较的是已经归档的成员记录；本审没有访问共享 STAGING、重新展开分发包或探锁。

核 v3 固定旧域的两把锁、单次非阻塞、WNOWAIT/最终 ECHILD、300 秒，以及 DRAFT_NOT_AUTHORIZED。已验成员不提供现场搜索路径首命中、旧运行退出、锁释放或后继写入隔离证明。若换执行域，须由原协调员完成隔离/统一入队和规格绑定。实际 setup 的 importArts 只证明其明列项目，不能推广为全部传递依赖均实载。又从历史项目依赖记录重数 ProofWidgets 26 件、8953504 B，逐看固定的两个 lakefile。过时的 package-lock 目标可先触发 npm install；errorOnBuild 由 mathlib 注入并在随后过时的 JS 目标中检查。故这 26 个旧身份不代替实际依赖新鲜度或新构建结果。目标 B06 仍需真实 Lake Built、命令退出 0 及对应完整产物与 trace；本审未运行 Lean、Lake、npm 或原控制器。

签署：ThirdBatch10 独立审查角色。
