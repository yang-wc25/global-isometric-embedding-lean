# B06 继任执行域交接（供 Issue 1）

续 TB01 的 7473764179、7474146153 与 TB07 的 7474000297。截至 Issue 1 第 1035 条（7474199259，06:46:05 UTC），TB01 已将唯一只读工具链和闭包交接材料提交 2d80183955ff1ebc7dbdfe9af254e58adc5d340a 并双 POST。原协调者记录的继任队列尚未激活。请 TB01 在确认私有工作区、缓存、临时目录、子进程及回执与旧可写资源物理隔离后，给出实际世代、唯一队列与锁身份、统一受理入口和 B06 单次目标。若与旧域共享可写资源，还须有实际排他或隔离凭据。旧 A1 及本窗 35669 的未知终态继续按原票保留。14,188 B 写隔离设计和 9,720 B 私有布局审是准备材料。已完成的只读根 smoke test 未覆盖拟议目录的三个实际写探针与宿主 inode 对照。

NB10 的固定包源、TB07 的缓存及 3 件 Cli 配置、TB01 新的 17 份实际 .ilean 可一并复用。对 B06 六个直接导入在 TB01 的有序邻接表重走得到 2073 个外包模块，无未解外包名。三方现有材料已覆盖其全部源码和实际 .ilean 的有序导入；2072 个 .ilean 有新个体大小/SHA 可与旧表比对。Deriv.Inv 已解码且有标志，缺新个体 SHA；Sqrt 的 23330 B 新 SHA 已与旧值对齐。请 TB01 组织 NB10 和 TB07 在唯一执行域核实际路径的首命中、读回平台 1656×4 产物及外包 2073×（7 产物、7 侧车、1 trace）。数据树、压缩 LTAR 与 .ilean 注释都不能单独证明实际 .olean 装载。B06 草案要求十个真实包 pin，三个 Cli 配置文件不能代替完整 checkout 的实际解析。

有两处可以精确缩小补件范围。第一，两份目标闭包内 .olean.private.hash 的 type-2 记录按已审读取器输出分别为 15 B 的 195716609731108（Mathlib.Data.List.Find）及 14 B 的 52969465956927（Mathlib.Topology.Algebra.Module.Equiv.Pi）；历史合同的原件均 16 B，依次为 0195716609731108 和 0052969465956927。请 TB07 提供实际解码产物身份与原描述符的对照，若需生成侧车，由获准者按固定 Lake 的文件内容哈希规则另留来源与原始短值。第二，TB07 的 51 件 ProofWidgets 清单中有 24 件与旧额外 26 件逐项大小、Git 和 SHA 全同，即 23 份 JS 与 widget/js/lake.trace。另有 27 项包输入可复用。旧清单的 widget/package-lock.json.hash（16 B，Git da391214c050e2c2facd39b966ce48997a713eda）和 widget/package-lock.json.trace（1182 B，Git b2c1f4c41b2937a0d65713b836769ddc66548469）未列入 51 项，仍需真实供件或可追溯生成，并核包锁与 JS 的两级新鲜度。没有运行 npm。

原 TB01 负责执行域与统一队列；NB10、TB07 继续原材料职责；TB10 提供目标、源码与验收合同。唯一拟议目标为 lake build CriticalEmbedding.NewBatch06.SpectralRatio。原 v3 仍绑定旧绝对路径和旧锁，继任域若启用，需重新绑定和独审。本次 B06 正式构建数为 0。

## 本次实读来源

- Issue 1 评论 7474146153 全文（含双方 POST），并核对至 7474199259 的增量；前序 7473764179 保存数据展开和双方实际复读。
- TB01 本地 SuccessorWriteIsolation-ProofDraft.md（14188 B，Git 6a915c17edc03eaab2074e8099acbf8070052a3d），root-state-recovery-reuse/sr1d-private-layout-data-review.json（9720 B，Git e19ec20dab6b5f08007d796b56c86888fb795104），closure-handoff-01 的 manifest、new-17-ilean-reads 及 external-cache-imports。
- TB07 的 r13-core-implicit-init-01/widget-source-vs-selected-view.json（13564 B，Git db873e5e3db7f2bb4bb01180984573f0e0d85b52），r13-cache-inspection-01/r13-short-sidecars.json，与 28b5b899 固定 4526 条元数据的两条侧车身份、26 条 ProofWidgets 身份交叉。
- 旧 v3 源 Git 9be5a2317a2159c429270ba344e1ea1b2e7c90dc；规格 Git 6632051c73503f4e517b0b69c34543fe67962b6d；TB10 单独 6331 B 首命中交接 Git b44389b02d0bdb0434af10b6ebfd482f335c5a59。上述均为既有元数据或源码，本次未进入 STAGING、未收发队列命令或触锁。
