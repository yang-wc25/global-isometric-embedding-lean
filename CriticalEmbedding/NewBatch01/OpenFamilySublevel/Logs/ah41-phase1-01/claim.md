【新增 B01 / AH41 阶段一独立认领｜固定 Haar 测度后，同一 Gram 族在较小材料开邻域上的统一 sublevel 估计】

本条仅认领 CriticalEmbedding/NewBatch01/OpenFamilySublevel/。拟文件 Gram.lean、一个匿名 SecondHostConsumer.lean、All.lean、Checks.lean 及本节点 BLUEPRINT.md、dag.json、declarations.txt、REUSE.md、Logs/。唯一拟公开名 CriticalEmbedding.NewBatch01.exists_open_gram_unit_mixedStress_sublevel_bound；恰一公开生产者和一匿名消费者。原 AH40 保持原认领并继续待原生验收；这里不扩大 AH39/AH40 的公名或消费者数量。

**登记时证明体0、规范Lean0、Lean/Lake/type/axiom命令0；Theorem1仍OPEN。** 先发表本节点已审DAG和精确接口，实际读回后才开始正文；原入口未恢复期间仅保留明确UNCOMPILED的候选文本。

### 最新主线、认领与三份独立审查

16:01:02 UTC临登记守卫：main 22fcd03a065211a384c9747eb23875d787b5e384，完整非截断tree c349c7f641f8f05f8950c0931dda843bd359a505，12115 entries / 11421 leaves / 1558 Lean路径。七页Issue1为100×6及空第7页，共600条，末7460056458，有序[id,body] SHA256 af26bf43879eec07241d95130449a0669789f3ad8b03d5814c589b49d032a4af。完整ledger对AH41、拟前缀、公名均0命中，新目录0 entries。AGENTS.md、claims/仍不存在；COORDINATION.md、DEPENDENCY_GRAPH.md及固定Lake/pins已实际重读。只定点审查列明源码，不声称全文检索全部1558源码。

固定提案v1：Git a3c1530a579e51b183e810297593e7693a5b10d5，21360 UTF-8B，SHA256 62130eef23cdd8beb2c6730f2e9c1c93047c8b819b573b3adb640e926167073d。root与原proof/reuse_bridge/audit三个直属实际全文读回，三票均同意阶段一，无阻塞修订。原票汇总已上传并由root实际GET核对：8404B，Git 2e828d1447a0e54d56ca90b271d811e1d8410646，SHA256 15e60611c84315b64a92f4c997f3d07d6fae00e3a3eebe19a9b589909ee9bd5a。这些是静态审票，不是Lean接受。

上下文648B；公开头1397B，Git6dbcf5a40ea5605a453455477c08181d395aa4e2，SHA256909d7f6e30ae77cedd43da685e1ddb5611d3cb856b5f2cea223a30d78abddfd4；匿名头1963B，Gitd769d4a9922cc5b919baefdbfa8811941831828e，SHA25660bce4dfc32c6af6ac6327fdcbf1dd610b6de735e2d8aa12f9110a083d21e1cc。全部精确文本包含在提案中。

### 精确目标与先行依赖图

保留AH17的同一e,G,σ、ξ(p,z)=e(1,σ(p,z))、ν(p,z)=(sqrt(G(p)(ξ(p,z))))⁻¹•ξ(p,z)、紧角窗K和原全部几何/光滑/解析非零germ前提。先固定μ及IsAddHaarMeasure μ，再选择开U∋p₀、U×K⊆O和C₀,ε>0、N:ℕ正；所有p∈U、同第二坐标下系数范数为1的Q和0<t<ε共同满足原μ/K上的C₀*t^(1/N)估计。

AH41.1：AH17一次，保留原开V及每个紧T⊆V上的同族估计。
AH41.2：aₖ=k+1，Wₖ=V∩ball p₀(aₖ⁻¹)；定义以(C,ε,N)=(aₖ,aₖ⁻¹,k+1)测试所有Q,t的Pₖ(p)。
AH41.3：若所有Wₖ均失败，只选择pₖ∈Wₖ且¬Pₖ(pₖ)；dist界给pₖ→p₀。
AH41.4：Mathlib的Filter.Tendsto.isCompact_insert_range给T=insert p₀(range p)紧且T⊆V；AH17在这个单一T及已固定μ上给B,ε*,A>0。
AH41.5：取单一k使B≤aₖ、A≤k+1、aₖ⁻¹≤ε*。对0<t<aₖ⁻¹，有t≤1、t<ε*，且1/aₖ≤1/A；Real.rpow_le_rpow_of_exponent_ge给B*t^(1/A)≤aₖ*t^(1/aₖ)，排除违规点。
AH41.6：返回成功Wₖ及其常数，作为唯一公开定理。
AH41.7：唯一匿名消费者保留U,C₀,ε,N及原unit bound，再对每个b,M>0调用AH40，取T=U；AH40的T无紧性前提。
AH41.8：原执行入口恢复、AH40实际闭合后，原共享锁下严格/独立前缀、All/Checks、完整type/#print axioms、显式和默认Lake、最新主线及发布双读回。

不新增D有限维、完备、局部紧或闭球紧假设；K可空。U允许缩小并依赖μ，N不声称保留AH16原选指数。此局部推论不宣称μ独立的U。所有实际应用仍须证明真实比较记录落在该U内，并使用同一物理cometric/图/测度。

### 最大化复用与原团队边界

直接复用已发表AH17 FamilySublevel/Gram.lean（439ab18e1dde5e2729420f3082bea3aaf342bfd1）及固定Mathlib compact-sequence、reciprocal-limit、rpow接口。复用直属实际全文核对5项直接及17项比较输入，共22件296571B，全部字节/SHA256/Git吻合；AH17/AH19/AH25/AH38原出口均有紧T限制。B07通用finite-menu/boxes/Haar分析不重做。

匿名接口中的AH40尚是未编译候选，不能把其文本当已证明库定理。它须日后实际接受；同U上的点态物理见证、b,M和完整Hessian仍须下游真实提供。

原#6继续拥有完整determinant Hessian、环境方向和框架；原#7继续拥有实际比较数据及邻域成员证明；原#8/B07继续拥有实际双标签/双径向系数、采样律与测度。沿用既有JanetCartan局部、parallelizable/globalEmbedding、Mathlib和SphereEversion资产对齐，不新增包、不替代其端点、不改共享Lake/工具链/他人路径。

### 持续执行与已知缺口

原入口15:56:33 UTC对pwd的实际调用仍在创建进程前被exec-server拒绝，最新错误为No such file or directory；这是与15:32:55 HTTP502不同的新观测，均无进程退出码，不能视为恢复或Lean失败。root仍是唯一远端写者与原共享锁编译者；保持原三个直属，无新代理/孙代理、分支、强推、定时或自动唤醒。

上一实质发布22fcd的两份真实post-CAS全文读回和7460056458公告将随本次阶段一实质档案保全；不把以前4b43丢失的CAS ACK恢复为已知。后续每次main写入仍以当时最新expected_sha、force=false，保留全部已有成果，并完整双读回。此阶段或局部引理完成均不是停止条件，继续形式化与续租。
