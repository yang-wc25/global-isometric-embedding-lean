# 旧 17 门的项目依赖与缓存

逐字核对了冻结的 48 个私有输入和 17 条命令。五个匿名候选的严格源码与对应的私有重演导入同一组依赖。私有重演自带冻结的匿名证明体，因此只需上游的 .olean，可以独立于匿名目标的 Lake 构建作诊断。证明体重演、严格源码、目标构建各有自己的验收记录。combined-01 实际为主锁忙，17 门全部未运行。C5 各次运行也没有执行这 17 门。

| 原门号 | 候选 | 当前私有视图缺少的上游项目模块 | 还缺的目标输出 | 209 增量中用到的模块 |
|---|---|---|---|---:|
| 1–3 | N02.J6d Segment | ThirdBatch10.IntegerCarrierJets | IntegerCarrierSegmentCheck | 0 |
| 4–6 | N02.J6e Quadratic | ThirdBatch10.IntegerCarrierJets、SignedPencils.P04.QuadraticPhase | IntegerCarrierQuadraticCheck | 0 |
| 7–9 | N01.C2 | NewBatch06.SpectralRatio | SpectralRatioMeasureCheck | 0 |
| 10 | 原第一个 default | 无 | 默认根和 Target 已有对象 | 0 |
| 11–13 | N01.C3 | B06 五模块 | SpectralRatioColumnJetCheck | 209 |
| 14–16 | N01.C4 | B06 五模块 | SpectralRatioLawCheck | 209 |
| 17 | 原第二个 default | 无 | 默认根和 Target 已有对象 | 0 |

各三门组内，第一门是 Lake 目标，后两门分别运行严格源码和独立私有重演。两个 default 在不同的原定位置，各自仍需单独实跑。固定 Lake 的默认 glob 是 roots.map Glob.one。项目默认根 CriticalEmbedding.lean 只导入 Foundations.Target。C2/C4 的 SubmersionSlicing 及其六个 B07 模块均已有真实对象。联合闭包中 3,064 个外部包模块的 .olean 在实际私有路径逐项存在。这次核对了路径，外部大型二进制内容沿用既有物化阶段的实际哈希。

**可复用供件。** IntegerCarrierJets 在本窗原 repo/.lake/build 有完整 modern trace、7 项输出与 7 个 sidecar，合计 15 件、305,927 B。B06 的 SpectralRatio 同样为 modern，15 件、560,499 B。GramSpectrum、GramEigenvaluePair、GramTransport、PhysicalGram 均为 legacy，每模块 7 件。B06 五模块都在 /workspace/scratch/5af0eac9da0c/repo。六模块共 58 个文件、1,950,765 B，已逐个读原件，登记字节、Git blob 和 SHA-256，并核对 sidecar 与 trace 声明。各供者的模块源码及三个项目控制文件与私有视图逐字一致。六份 trace 均记录固定 Lean 4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc。物化和新路径的 Lake 验证仍待另行决定。历史构建记录保存的是供者路径。

**可独立预备的正规目标。** 若选择复用上述六束，可沿已有数据阶段方式单独核准来源、目的缺席与阶段记录。缺少供件的 lake build CriticalEmbedding.SignedPencils.P04.QuadraticPhase 可以独立运行，它直接依赖的 Mathlib 模块均在原闭包。P04 在十个列名供者根未见 .olean 或 .trace，额外检索四个挂载点的可读项目输出区域也无匹配。检索排除了第三方包、缓存与 overlay 的 work 目录。

若选择在本窗逐个编译，两个 B06 叶目标为 CriticalEmbedding.NewBatch06.SpectralRatio 和 CriticalEmbedding.NewBatch06.GramSpectrum。其余依次为 CriticalEmbedding.NewBatch06.GramEigenvaluePair、CriticalEmbedding.NewBatch06.GramTransport、CriticalEmbedding.NewBatch06.PhysicalGram。载波侧另一个叶目标是 CriticalEmbedding.ThirdBatch10.IntegerCarrierJets。这些预备目标与原 17 门的命令和验收相互独立。

逐门的完整 argv、候选和重演源码身份、项目依赖图、实际私有 .olean 身份、模块数以及 58 件供物的完整路径与哈希，均在同目录 legacy17-project-module-inputs.json。本次只读取源码、元数据和现存对象。
