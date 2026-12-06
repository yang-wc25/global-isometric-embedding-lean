# T25：真实一阶参数满射推出统一正则零点——未编译候选

## 当前结论与验收边界

本包保存完整生产者和两个实际匿名消费者，状态为 **UNCOMPILED OFFLINE DRAFT**。源码静审完成；T25 实际 Lean 命令、原生类型/公理查询、新增原生验收均为 **0**。没有 T25 编译退出码或构建日志可以报告。规范路径 FirstJetRegularZeros.lean 与 FirstJetRegularZerosChecks.lean 在准备时仍不存在；本包的 .lean.txt 文件不是已验收模块。

本窗累计已发布验收名仍为 **98 = 81 个 theorem + 17 个 def**，含四个历史具名检查；最近一次联合原生构建覆盖 96 个，不能把两者混为同一构建结果。T18 第三轮运行仍为 UNKNOWN。T19–T24 八份旧候选及本包均不增加上述计数。论文 Theorem 1 仍为 OPEN，未确认致命反例。本包完成不是停止条件。

本文件记录发布前快照。实际 CAS、随后发生的双重发布后读回只能在动作发生后记录，不能预填为成功。本包携带的是 T25 阶段一已有的真实发布后回执。

## 先图后证明的门禁

登记为 Issue #1 的 [7453733453](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7453733453)。阶段一提交为 [91c38c33bc7ef66a81bb61b025b99b2526b7077d](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/91c38c33bc7ef66a81bb61b025b99b2526b7077d)，包含 plan、reuse、registration 及前一包的实际回执。

阶段一 CAS 实际发生于 2026-12-06 07:42:46 UTC。根代理在 07:43:13、独审在 07:43:28 完成完整发布后读取。根代理直到 07:44:48 才明确授权原证明代理写候选体。相应授权原文、哈希及两份已发生回执均在本包 REVIEW.json 或随附凭据中保存。

阶段一已固定 35 份选定来源，共 864883 字节及 19 条 API 位置；这是选定输入范围，不声称读取了完整导入闭包。继续直接复用固定 global-embedding-lean 和 Mathlib，不新增依赖仓库或修改 lakefile。原十窗和新增批原认领边界沿用登记。

## 唯一公开声明与源码身份

公开名为 CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion。832 字节、16 行、无末 LF 的登记声明头在生产者中逐字出现一次；Git 1a305e91f80d8d837f04f9147d2e1f0ddae7a0b6，SHA256 203cb2038af00b8f5b000f4b80efaef060292841be763512ad982cd090396040。

声明只要求 X/F 各自的实赋范空间与有限维性六个调用者实例；S 是任意联合开集。J(a,x) 由同一个 f 的值和实际材料 fderiv 组成，hJ 要求这个真实 J 在 S 内光滑。hsur 仅在实际坏零点要求“参数到完整一阶数据”的实际 fderiv 满射。结论保持“几乎处处 a，对 S 内全部 x”的量词顺序。允许 p=0、X 或 F 为零维及 S 为空；未增加内积、紧性、定向、连通性或全乘积域假设。

| 文件 | 字节 / 行 / 末 LF | Git blob | SHA256 |
|---|---:|---|---|
| FirstJetRegularZeros.lean.txt | 8301 / 168 / 1 | 4e5ac5241a11b2bc34c3840610d56ba0faecb7e7 | 27b7cc3cf47ea5cf92294161f771a3210e15ed8d14267848081d232f1dbae2ed |
| FirstJetRegularZerosChecks.lean.txt | 3938 / 89 / 1 | 1196ededd57231cc4bb7110277b112fc67ce3567 | ba4db9f49bb930d3d08d75390fb5ff94dddf23ad899c7a178e9851c54a13002d |
| initial-observer/FirstJetRegularZerosChecks.lean.txt | 3928 / 89 / 1 | 8176feb683533d3dcc3d65cfe306feaa815bc4b1 | e691e6efcced420e7d758babad583b9f045ba865bec317fbce733921aad79cdf |

最终两份候选合计 12239 字节。生产者只有一个公开 theorem，没有新结构或具名私有辅助；观察器只有两个匿名 example。生产者三个普通 import 固定为 GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull、GlobalEmbedding.Paper.AvoidanceCountableLocalNull、Mathlib.LinearAlgebra.Dual.Lemmas。观察器只普通导入生产者，没有依赖 T19–T24 未编文本。两份首行均明确标记未编译。

## 实际证明链的静态核查

| 节点 | 源码中的真实义务与处理 |
|---|---|
| RZ0 | 固定 P=Fin p→ℝ、整个连续对偶 Λ、Y=(P×X)×Λ、同一个有限基 b、开域 W=fst⁻¹(S) 与参数投影 α。 |
| RZ1 | 材料导数 D 不满射时，其实际像遗漏某个 b_j。利用代数对偶分离、有限维连续性及非零标量归一化，得到 θ∘D=0、θ(b_j)=1。没有假设 F 非零。 |
| RZ2 | H_j(w)=((J(w.1).1, w.2.comp J(w.1).2), w.2(b_j)-1)。R_j 同时保留原实际坏零点条件和 H_j=0；hJ、CLM 复合及求值规则支付光滑性。 |
| RZ3 | 参数切片固定材料点 x。真实 DH_j 在 ((δa,0),μ) 上的第二分量是 θ∘δD+μ∘D，两个积法则项均保留；最后分量是 μ(b_j)。 |
| RZ4 | 给目标 ((v,ℓ),t)，取 μ=tθ、K(u)=ℓ(u)b_j，由原 hsur 选同一个 δa 实现 (v,K)。归一化最后一槽由协向量方向支付。 |
| RZ5 | 实际导数像为全空间；借助代数对偶到连续对偶的真实线性等价计算维数，得到 p+d+r < p+(r+d+1)。 |
| RZ6 | 调用既有局部欧氏投影零测定理，再把 α''(R_j∩V) 按同一见证包含到 α''(V∩H_j⁻¹{0})。既有可数局部零测定理作用于整个 R_j；不要求坏集可测。 |
| RZ7 | 每个坏参数投影都落在有限个 α''R_j 的并中。θ 是辅助空间变量，不是不可数并指标；零测集外得到同一个 a 对全部 x 正则。 |

静审还保留了适用范围：这是完整参数一阶满射的充分条件。B01 只扰动第二张图时，其第一张图材料导数不能被参数任意改变，仍需原商秩分支；本包不替代该几何义务。Reference 原认领的实际法丛族、图与端区、零流形及全局几何仍由原路径承担。

## 两个实际消费者

C1 使用 f(a,x)=a₀+a₁x，允许任意联合开集 S。材料导数真实计算为 a₁•id；固定 x 的参数一阶映射本身连续线性。对目标 (v,D)，同一参数方向取 (v−xD(1), D(1))，由实线性关系 D(u)=uD(1) 同时支付两槽。随后真正调用公开定理，从材料导数满射推出零点处 a₁≠0。

C2 以 p=0、X=F=Fin 0→ℝ、S=univ、f=0 真正调用公开定理。目标次单性只用于排除坏导数前提，再取公开定理返回的几乎处处结论。没有绕开生产者直接证明最终消费者结论。

## 静审发现与精确修订

原观察器保存在 initial-observer 子目录，不丢弃。最终观察器相对原稿只改第 43、44、88 行：

1. if_pos 改为 ite_eq_left。
2. if_neg 改为 ite_eq_right。
3. #check @FQN 改为登记要求的 #print FQN；#print axioms FQN 保留。

前两项由固定 Lean 4.35.0 源码 src/Init/Core.lean 第 1179、1188 行确认；旧名在 1185、1194 行明确标为弃用。根代理完整读回的 Core blob 为 23e784c3806badcabd1e8f19c50946d66bc3c87a，且已绑定 Lean 提交 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。另完整读取本窗既有 wick round-1/HermiteWickOperators-strict.log，1798 字节，blob 41ca864da7642cee54e1597d85418b1efaa09567，保存了旧严格运行对两名的实际拒绝。这是历史日志，不是 T25 的新编译。

根代理及原三直属均完整读取最终候选，并复算身份。定义/复用与独审分别保存 v1 退回票和 v2 归档票；作者亦完整回读生产者、最终观察器及冻结头。没有发现其余确定数学或签名差异。所有票明确区分源码静审与原生验收。仍待 Lean 实际支付分离引理实例推断、嵌套 CLM/切片的定义约简、维数化简和两个消费者的严格类型检查。

## 原执行器及恢复门

2026-12-06 08:00:01–08:00:06 UTC 的人工轻量恢复检查仍在原环境进行。pwd 工具在创建进程之前返回 HTTP 502；原 T18 R3 session 84598 返回 Unknown process id。本轮新 Lean 命令为 0、新执行器为 0。原始错误仅保存字节长度与 SHA256，避免把内部服务端点写入仓库。无法从这些错误推出 R3 成功或失败。

恢复后先检查原 T18 第三轮进程、回执、日志和产物，再决定是否重试。必须在原环境同步实际最新 main，保留其他窗口全部成果，并遵守共享锁 /workspace/shared/critical-lean-build.lock。生产者及观察器都使用 -j 1 -DwarningAsError=true；实际执行完整类型和公理查询，仅标准 Lean 公理的子集允许通过。联合 Lake 范围在阶段一快照为 45 目标，恢复时须按真实源码刷新。最终 Theorem 1 仍另需全仓端到端构建和签名、公理审计。

完整待执行命令保存在 REVIEW.json 中。未填写预期退出码冒充结果；未减少原生门槛。归档完成后继续既定并行形式化工作，并保留 T19–T24 原待验队列，不创建新团队、孙代理或自动唤醒。
