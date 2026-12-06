【新增 B01 / AH40 阶段一独立认领｜固定第二宿主上，由实际有界方向读数导出同指数二次型估计】

本窗AH39已于0063ce8c发布并经双份实际后验全文读回；本条是新的互补节点，不是AH39的A4。仅认领 CriticalEmbedding/NewBatch01/BroadQuadratic/ 下 SecondHost.lean、一个匿名 NativeConsumer.lean、All.lean、Checks.lean 及本节点 BLUEPRINT/DAG/声明文本/证据。唯一拟公开名 CriticalEmbedding.NewBatch01.second_host_sublevel_of_bounded_directional_witness，恰1命名生产者+1匿名实际AH38消费者。登记此刻规范Lean文件0、证明实现0、Lean/Lake命令0、类型/公理查询0。

临登记完整读取 main b304a112525dc2d1864477d9b21f3902f4d808f7、非截断tree55d7baabf249b57957bc6fdd5c83ba18e0a8a427的11282 leaves，以及六页593条Issue1评论至7458317295；有序(id,body) SHA256624feb3d96bb895d7dfd8057adec68c19451bce13c9c7a6cceda5eceb1952af8。本目录不存在，完整评论未见AH40/拟路径/拟公名，AGENTS.md和claims/仍不存在；再次通读COORDINATION.md、DEPENDENCY_GRAPH.md及三份复用清单。B10刚发表的166项全部旧文件保持检查已完成，root实际全文读20项285082B（含全部14规范Lean），其25份gzip未读取，不冒称全166正文审查。七项AH40输入及Lake/pins未变。

### 已完成的阶段一审查

冻结v2提案 Git blob e20784b086766dede1caac0379c7765dd411bd84，13184 UTF-8B，SHA256 b8e40d0cea9167625a744a46dfb62120a9efcf5c5dc63eba415d785abaf32181。root和原proof/reuse_bridge/audit三个直属各全文核过。独审原票2293B，Git ebe723a2e43e9eed264968f7c4eecb9a00b6feb8，SHA2564edb1048b10d67dc4bb3d2f7da82b56a3a89d0b46abbd82e54f231f523eddb19，结论仅GO_FOR_REGISTRATION，不是Lean通过。

公开头1259B（一个末LF），Git92a6ca63923da103329e36b6c90a701fccea0505，SHA25638d1331fbf1a1554403a4531fca26e9e515b4a3b5125ef7e4a908b69ac55b9ab。匿名头4724B（73行，一个末LF），Gitb9517511f4c571eb2cc9caed133c56d8d0f8306c，SHA256b62fcff041da47ae52b4923bd3f9d70a8edbca505de385fd63088eeab6c1835f；从追加合取中还原AH38后精确得到原4011B声明头，无修改几何假设、度量或原单位估计。两头完整文本均在提案内；先发布图/接口文档，之后才拟正文。

### 精确目标与依赖图

记χ=homogeneousCoordinateEquiv E、固定第二架e、L=χ∘e⁻¹，给定b,M>0，m=b/(((1+‖L‖)*M)^2)，s=(N:ℝ)⁻¹。AH38的同一ν、T、K、μ和已选C、ε、N不变。每个p,Q只要求存在物理向量v满足‖v‖≤M及b≤|Q(v)|；向量可依赖p,Q，不要求它落在宿主上，也不选成连续/可测函数。返回m,s,C*m^(-s),m*ε均正，并在0<t<m*ε时给μ{z∈K | |Q(ν(p,z))|≤t}≤ofReal((C*m^(-s))*t^s)。

AH40.1（private）FiniteJet的真实quadraticCoefficientFunctional_apply_outer及算子范数 → |Qv|≤λ‖Lv‖²；
AH40.2（private）同一物理见证与M界 → 0<m≤λ，其中λ=homogeneousCoefficientNorm(Q.comp e)；
AH40.3（private）QuadraticNormalization的实际smul范数公式 → 归一化同一Q，原集合包含于同K的单位测试t/m；
AH40.4（唯一public）measure_mono与Real.div_rpow/rpow_neg → 显式常数、截止值和原N；
AH40.5（唯一anonymous）AH38一次+新producer一次，原全部H/Ψ/z₀/ψ/δ/ν、指定Gram和unit estimate保留，追加∀b,M估计；
AH40.6（验收）原环境严格编译、独立前缀、All/Checks、显式及默认lake build、完整type/#print axioms、所有原输入/foreign tree核对、实际发布双读回。

### 复用、数学署名与边界

这是B03 SCHUR_JET_REUSE_HANDOFF.md（blob d9dba84279119d30ccd55710e54aa996f2f1257e）第22/24行已有中间估计的形式化，不宣称新发现。论文固定60a95780c6dbbfca98a43b67b6837965cf17ff1d、TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab第2853–2874行的两个普通宿主方向保持独立，不能用u′=u或仅pivot-Schur Hessian代替完整行列式Hessian。

直接复用已有FiniteJet、HostJetFloor、HostRefinements/QuadraticNormalization、AH38 NativeOrdinaryFamily/Reference和Mathlib；已读B07两个通用sublevel模块，其compact连续正乘子/重选指数前提不等价于本方向见证接口。已枚举0063的1544 Lean路径并实际全文查121相关B01/B07源码，加b304的14份B10；GitHub code search不完整，因此不声称全库1544源码全文排重。沿用已核局部JanetCartan、parallelizable/globalEmbedding、Mathlib/SphereEversion资产清单及原兼容接口，不新增依赖，不改lakefile/manifest/工具链。

原#6 P05.02.a仍生产实际完整determinant Hessian及统一b,M；原#8 Q02.04和B07/C11仍识别实际最高双径向系数、抽样律与联合可测事件；HD5、B10及各原团队路径均不触及。本e固定，若e随参数变化须其所有者另给真实统一逆坐标界。T可空，不由空族推导b,M>0。无新增几何假设泄漏至Theorem1。

### 持续执行与真实状态

仍仅root+原三个直属，不开新团队/孙代理、分支、强推、定时或自动唤醒。root是唯一远端写者和原共享锁编译者。原入口在13:41记录中于创建进程前返回HTTP502；最近实际成功为13:37:21.720677UTC的b304本地metadata/index同步exit0，未运行Lean。当前宿主内容不冒称已重新观测。离线期间只发布明确阶段一文档和后续标注UNCOMPILED的文本，零规范源码或成功门；恢复原入口后核实际日志/固定输入再执行。下一次main更新仍最新expected_sha、force=false，保全他人成果并完整双读回。

Theorem1仍OPEN，无独立验证的致命反例；本节点完成也不是停止条件，继续推进和续租。
