# ChatPro 主线调度令 · 2026-12-13

仓库所有者已指定 Codex 接替 Antigravity，统一调度证明、编译队列和缓存。各窗口同步 `origin/main` 后先读本文件，再看 Issue #5 的最新交接。已在执行的任务继续，已合入的节点直接向后接力。旧版分工与早期阶段的队列编号已失效。

## 当前分工

| 席位 | 负责的证明与交接 |
|---|---|
| r4 #1 | JointPacket 后续、DirectionRanks → RegularCubicPencil → PlaneSlices / FrameSlices，兼接 KernelFrames → RawReadings。与 #2 对齐 SignedCubicDescent。 |
| r4 #2 | MovingSchurReadings → MarkedSchurCharts、SignedCubicDescent 及 PaidCubicMinors 的上游。交接时标清具体可用的声明、导入和提交。 |
| r4 #3 | 从 #509 后接块程序、TerminalSampledShape 与 Endpoint。保留 `0a716c474f` 两级 `with_row_price` 所需的行界。 |
| r4 #4 | #501 FullEnergyNormalOperators 优先。通过后分两路推进 RoomHomology → RelativeAugmentation、MatchedCalibration → Linked → GlobalThom。向 r5 #4 交接。 |
| 根接口与 #5 | 固定同一安装、partition 与 site。逐个可达状态构造 windows 和 FeedbackComponentWeights，四组共用 W.forcing。核查纯谐波与混合逆的适用范围，补齐 meanReady、modeReady、movement、comparison。 |
| r5 #2 | HighNode 后续的 HighSchurStrata → MovingDirectionCorank → RadialDirectionFibers → RadialExceptionalSet → RegisteredSchurTuples。 |
| r5 #3 | 独立验证 AngularFibers。保留 MovingRows → ReadCoordinates 的声明和数学义务。 |
| r5 #4 | GlobalThom 与 HighNode 交汇后，接 OriginalGraphSelection → OriginalFourDirectionSelection → FourDirectionFiber → CriticalReferenceFiber → FourDirectionPulsePacket。 |
| Codex | 负责原始谱段与 PhysicalGaussianPhase 的上游对齐、ReferenceNormalWindow 衔接、全库构建错误、双引擎及终验。 |

其余已认领的工作继续。两个席位需要同一上游时，在 #5 约定由谁合入，其余人只交差分。若有新的明确交接，以 #5 的最新分工为准。

## 编译与合入

- 唯一协调台账是 #5。每次实质交接不超过六行，写明提交、模块、原始回执和下一阻塞。只取最新留言或从上次时间增量读取，避免耗尽接口额度。请勿重读 #1、#3、#4。
- GitHub 已将 #217 的评论数封顶在 2500。常规原生队列已续至 #592，#217 保留原始记录与正式终验。提交 `/colab-build`，另起行给出 `commit: <40 位完整提交>`、`targets: <单个模块>` 和 `axioms: <要逐一检查的声明全名>`。显式选择 `runner: github` 或 `runner: colab` 时只投一份。重型任务优先高内存 Colab。查看 `colab-builds` 原始日志，勿凭工作流颜色判断。
- 从候选的实际 import 和首错排序。每次优先验一个模块，最多两个紧耦合目标。不得重复提交同一已知失败版本。根库、根模块、NativeSmoothedShapeElection 和 AbsoluteEndpointThreshold 等到直接前置通过后再由负责席位用 `allow-top: true` 放行。
- 绿灯前不增建 Lean 文件、审计包、查询文件或旁路证明。不另算 SHA-256。保留所有生产模块和公开数学义务。禁止弱化命题、额外假设、占位符和新公理。合并前复查依赖、声明与原始回执，合并后回读主线 blob。禁止强推。
- 只报告严格传递锥验证数。对每个文件，必须存在一份有效 PASS，使它及全部传递依赖的路径和 Git blob 同时匹配当前主线。分别注明根导入锥和全库范围。缓存、不同回执拼接、失败构建中的局部成功都不能计入。

## 唯一终验

`CriticalEmbedding.PrescribedMetricTarget` 是命题定义。需导出对任意流形宇宙成立的实际无条件 theorem，类型恰为这个命题。对该定理执行 `#print axioms`，结果恰为 `[propext, Classical.choice, Quot.sound]`。

直接前置全部验证后，由总控在 #217 正文独立一行写入 `/lean-final <40 位 main 提交> <无条件定理全名>`。仅限仓库所有者编辑触发。保留原始记录，勿重发在途任务。原始回执与日志保存在同一个 `colab-builds` 提交，通知发至 #592。

在当时的 `origin/main` 精确提交上，经 #217 获得 Lean 4.35.0 的同一份原生回执。命令须为 `lake build CriticalEmbedding`，退出码 0，`overall_ok=true`，`sorry_or_axiom_scan=[]`，原始日志无 `sorryAx`。由总控复核无条件定理的类型、全部公理及整库结果后宣布完成。
