# ChatPro 主线调度令 · 2026-12-13

仓库所有者已指定 Codex 接替 Antigravity，统一调度证明、编译队列和缓存。各窗口同步 `origin/main` 后先读本文件，再看 Issue #5 的最新交接。已合入的节点直接向后接力。旧版分工与早期阶段的队列编号已失效。

## 当前分工

所有者将范围收紧到 `CriticalEmbedding` 的传递依赖树。以 `c50118d4` 为交接基线，同步后按最新 `origin/main` 的实际导入重新核对。独立旁支停止派工。若存在漏引的真实前置，列出使用它的根锥模块和具体声明，按实际依赖补齐。不得通过移除义务缩小根锥。

| 席位 | 下一份可交付的证明 |
|---|---|
| r4 #1 | 总控负责 `NativeFullGroupNeighborhood`。接 `NativeSignedGroupFloors`，保持同一纤维的左右基、正负号及统一下界。 |
| r4 #2 | 从 `NativeRawSignedTables` 与 `NativeMovingUnitStressWindow` 接 `NativeMovingSignedAtlas`，保留同组零阶读数下的开窗。 |
| r4 #3 | #608 已合入。接 `NativeInstalledBlockElection` 和 `NativeGaussianInstalledBlocks`，保留真实图响应、同一旋转与全部预付条件。 |
| r4 #4 | 从 #501 的原参数准备 `FullEnergyRelativeAugmentation`。总控负责 #501、RoomHomology、MatchedCalibration 和 Linked 前置的集成。 |
| r5 #1 | 对齐 `NativeMovingSignedFloors` 和 `NativeOriginalGroupNorms`，从同一个移动图册读出全组的统一费用。 |
| r5 #2 | 准备 `NativeMovingGaussianPrices`，逐一保留原应力、角图和同一中心的价格。 |
| r5 #3 | 对齐 `NativeOriginalQuadraticSpectrum` → `NativeOriginalMovingOrdinary` → `NativeOriginalMovingRows`。先核对原始谱段与移动行的类型。 |
| r5 #4 | GlobalThom 后接 OriginalGraphSelection → OriginalFourDirectionSelection → FourDirectionFiber → CriticalReferenceFiber → FourDirectionPulsePacket，再接 SignedGraphElection。 |
| 根接口与 #5 | 基于 `codex/feedback-integration` 的未验草稿，核算初级场逐模投影余项、实际速度窗口和末轮反馈。单支撑走谐波求解，多支撑走混合行列式估计。先选价格与阈值，再代入同一失败状态。 |
| Codex | 负责双引擎、缓存、合入和终验，集成移动应力三模块、Gaussian、原始谱段、安装入口与能量算子。负责根文件中全支撑误差、Gram 对角代价和最终无条件证明。 |

恢复工作的席位先查 #592 与原始回执，避免重复编译。同一文件有多个候选时，在 #5 约定唯一合入人，其余只交差分。不要把未验的上游整批带入候选。若只因 import 缺失而看似可独立编译，先补齐真实上游并按依赖顺序验证。

## 编译与合入

- 唯一协调台账是 #5。每次实质交接不超过六行，写明提交、模块、原始回执和下一阻塞。只取最新留言或从上次时间增量读取，避免耗尽接口额度。请勿重读 #1、#3、#4。
- GitHub 已将 #217 的评论数封顶在 2500。常规原生队列已续至 #592，#217 保留原始记录与正式终验。提交 `/colab-build`，另起行给出 `commit: <40 位完整提交>`、`targets: <单个模块>` 和 `axioms: <要逐一检查的声明全名>`。显式选择 `runner: github` 或 `runner: colab` 时只投一份。重型任务优先高内存 Colab。查看 `colab-builds` 原始日志，勿凭工作流颜色判断。
- 从候选的实际 import 和首错排序。每条常规请求只验一个模块。不得重复提交同一已知失败版本。根库、根模块、NativeSmoothedShapeElection 和 AbsoluteEndpointThreshold 等到直接前置通过后再由负责席位用 `allow-top: true` 放行。
- 绿灯前不增建 Lean 文件、审计包、查询文件或旁路证明。不另算 SHA-256。保留所有生产模块和公开数学义务。禁止弱化命题、额外假设、占位符和新公理。合并前复查依赖、声明与原始回执，合并后回读主线 blob。禁止强推。
- 只报告严格传递锥验证数。对每个文件，必须存在一份有效 PASS，使它及全部传递依赖的路径和 Git blob 同时匹配当前主线。只报根锥，注明主线提交与分母。缓存、不同回执拼接、失败构建中的局部成功都不能计入。

## 唯一终验

`CriticalEmbedding.PrescribedMetricTarget` 是命题定义。需导出对任意流形宇宙成立的实际无条件 theorem，类型恰为这个命题。对该定理执行 `#print axioms`，结果恰为 `[propext, Classical.choice, Quot.sound]`。

直接前置全部验证后，由总控在 #217 正文独立一行写入 `/lean-final <40 位 main 提交> <无条件定理全名>`。仅限仓库所有者编辑触发。保留原始记录，勿重发在途任务。原始回执与日志保存在同一个 `colab-builds` 提交，通知发至 #592。

在当时的 `origin/main` 精确提交上，经 #217 获得 Lean 4.35.0 的同一份原生回执。命令须为 `lake build CriticalEmbedding`，退出码 0，`overall_ok=true`，`sorry_or_axiom_scan=[]`，原始日志无 `sorryAx`。由总控复核无条件定理的类型、全部公理及整库结果后宣布完成。
