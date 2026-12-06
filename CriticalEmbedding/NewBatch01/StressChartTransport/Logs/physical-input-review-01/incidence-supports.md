【新增 B01 原#3/#4只读衔接｜共同短核、三类旗、实际私块与带资格有色核心】

本条不新增认领、Lean名称或源码，不改变原Incidence/Coefficients边界。root、proof与audit分别从固定论文和实际公开接口复核。当前远程基线4c8d66c363acdd5bfb06424c4fd661c4126811a3；论文固定60a95780c6dbbfca98a43b67b6837965cf17ff1d，TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab。结论仍以实际raw选择和稀疏排斥为上游义务，没有将接口前提当作完成。

### 1. 形式行与同一真实P

[原稿347–365](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L347)的old held names是点平方、每条移位边平方和孤立平方，尚不含optional line squares。边条目唯一消元后剩下Iᵢ(D)=Dᵢᵢ+ΣₐDᵢₐ/cᵢₐ=0。原行系数映射单射，不能只识别形式矩阵支撑而丢失原始name。

已公开[OldRowSynthesis.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Incidence/OldRowSynthesis.lean) blob bdd9fc77049b037a73616ec168781910ca9990c8 的congr_formalMatrix_synth（268）对任意同一P证明PDPᵀ就是这些实际行的加权和，无rank/独立性前提。原#4具体FiniteOldPlane/OldPlaneInventory/OldPlanePayments已提供4n条保留线、无四环及真正移位读数；不再造抽象图替代。

秩r对称D有r阶可逆主子式；所有非零列落在r个主元闭邻域并内。r≤2时支撑≤2(Δ′+1)。排除两独立短核用的是两个短支撑的并，j≤2d′，loss-two余维2(n−j+2)>n；这不意味着整个ker P至多一维。半定D由PDPᵀ=0得im D⊂ker P，秩二将违背短唯一；异号秩二在同一支撑写u⊙v，(Pu)⊙(Pv)=0使至少一因子属于ker P。故所有非零关系共享一个短射影u。

[ShortNullReduction.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Incidence/ShortNullReduction.lean) blob d61bb7806b6fc67df18aec94d732c1b1a6ad42e6 的exists_shared_factor_for_null_family（185）已经对同P、一整个D族、一个非零锚证明共享因子，含零关系。其hrank/hzero/hcols/hunion仍须由实际选择供给。原#4 [rectangularRankBadProjectionNull](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Coefficients/Continuation/RectangularRankIncidence.lean#L39) blob0a01094449bd7e91c2e6a38d3190d425922dd545已有真正Schur正规方程和坏投影零测；缺的是实际共享基本输入的指定读数满射/共同数值选择，不能笼统重报‘矩形rank-stratum未证’。

### 2. 三类旗不要求普通依存集合离散

[原稿367–390](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L367)：令S=supp u，内部非边给vⱼ/uⱼ+vₖ/uₖ=0，外部非零v只能位于S的公共邻点。再加所有Iᵢ，仅三类固定射影方向可保留第二个自由度：(i)单个line；(ii)两个point有保留的公共line i且uₐ/cᵢₐ+uₐ′/cᵢₐ′=0；(iii)line中心三点路径且uₐ/cᵢₐ=uₐ′/cᵢₐ′=−uᵢ。其余邻接/非邻接对、各三点形及至少四点的两侧分布，由非边方程和至少一条有效I读数压到≤1维。无四环只用来限制公共邻点与2+2形，并未假设整张图为树。

普通两微分的共线比可以沿一维集合变化。例如局部f=x₁、g=x₁²+½Σₖ≥₂xₖ²，沿x₁轴有dg=2x₁df；固定比率只取该轴上的一个点。全局Sⁿ的两个坐标函数也给一条相关大圆，而每个固定非零线性组合仅有两个非退化临界点。例子只说明量词，不是论文全模型的反例。因此只须对有限名单的固定旗函数同时Morse，再由紧性围住有限临界点。

ρ>0处用值变分为零的专属补充F，ρ·dδF给各改写槽独立一阶变化；形式图删除整line星，原槽名保留为isolates。尚存具名旗只涉及未动line/point，已是原数据另一line的旗，选球时已排除。ρ=0处因非负光滑性有dρ=0，实际一阶精确等于旧数据；没有假设ρ的零集/边界是流形。可数布局库必须先固定，逐布局联合Sard及Fubini、对旧参数取可数交，再按实际临界点选择布局和好补充参数；不能事后每个标记重新选一套旧函数。

### 3. 私有块结论按模板类型分别成立

[原稿515–575](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L515)中同一类型的两份copy共享公共坐标，属于同一形式块；不同group/copy的私有坐标互异。五槽私有/私公条目给0至4阶矩；Vandermonde单射清除原五个行系数。三槽私公条目以非零移位和两个独立形式primary清除两个系数，再由私对角清除第三个。u,v,u+v只占两个基本输入，不允许假称三个独立喷射。

若该模板类型的组合为非零秩一λzzᵀ，非零行系数必令z具有该group私有分量；两个group同时如此将产生本不存在的私有交叉条目。其余group私有投影为零再由单射得原系数确为零。于是该类型只使用一个group的一份copy，基本指标至多六个。跨两个模板类型的关系可以各用一组，不可强化为所有类型合计只一组。

块间零项使u有两个活块时，v分别为λu和−λu；三个活块则v=0。完整enabled模板内的短u由实际register满秩与所选小数值子表独立排除。纯旧u最多2(Δo+1)个基本指标；纯fallback一个；跨块中旧rank-one项在图团上至多两个、每模板至多六个，故总有长度≤max{2(Δo+1),12}≤d的真实依存基本表。扩大模板后的Δ只用于稀疏主元排除，着色数仍使用Δo。

[AlgebraLemmas.fiveMoment_injective](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Incidence/AlgebraLemmas.lean#L18) blobde8cc700a629df9a34b372b3ce499b5fcd534f64 已证明给定五矩为零⇒五系数零，真正私条目→矩/六指标仍在G02.5/G03.2实际消费者中。原#3 [7424030283](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7424030283)已报告作者侧编过完整三旗、实际private清理及cofactor局部核图；当前main未发布这些续批模块，本窗不重复认领，也不把作者侧状态当已可import。

### 4. 真正短表→宿主→有标签紧核

对每个真实基本表j≤d，n×j矩阵rank b<j层余维(n−b)(j−b)≥n−j+1；实际横截逆像至多j−1维。正/零模式在相应开测试域用真实补充变分或恒零扩展，故可数光滑宿主覆盖整个Z，包括奇异激活边界。局部单位左核可由simple bottom eigenline延续，所有检测使用|wᵢ|，不需要全局定向。[原稿633–668](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L633)

可数紧坐标片上的Lipschitz性给dim_H Z≤d−1。用从属于eligible cover的光滑单位分解映入有限单纯形，逐维在高维face选一点避开当前紧像，径向投影到边界；离所选中心有正距离，故附近Lipschitz，且原零坐标仍为零。到(d−1)-骨架后，重心细分每个单形是一条严格face链，同维face的重心权不同时为正。若N为有限重心顶点数，取0<ε<1/N，权≥ε的逆像给同色互不交紧核，且其相对内部覆盖Z。不能直接闭合所有open stars而假定边界仍不交。每个face可选其中原顶点为固定eligible标签，标签资格因支持只缩不增而保持。

### 5. 同一关系给(M2)，然后一次分拆供所有后选系数

实际禁交是Kᵃ∩D_(g,1)∩D_(g,2)=∅，仅在需要a型资助的支撑附近保证一份完整copy可用。若三者相交，同一条真实左关系将同时有两copy的非零弱目标系数，违背同类型私有支撑分类。它不要求全M两copy不能同时关闭，也不要求全支撑始终固定同一copy。所有有限禁交（含同色、旧mask预算、type-disable）一起紧厚化，随后在两个good开区分拆每个实际系数。[原稿670–718](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L670)

直接复用[CommonCover.exists_buffered_common_copy_data](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Incidence/CommonCover.lean#L34) blobf418a5663f1ad9f837a224e3dd0a9f3e4de00c1b：同一compact cores先产V、χ，再∀后选smooth g在同V上分拆；所有原有限禁交保留，允许空source/copy。[GoodCopyDerivative](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Incidence/GoodCopyDerivative.lean#L28) blob0fd148298aada6beecd7087076aa5f5360779e7d给整个tsupport上的真实strength导数零。原#4 [PreselectedSiteCutoffs](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Coefficients/Continuation/PreselectedSiteCutoffs.lean#L70) blobb55ec2315d1a2fb723bba06595515ebf50e8ff8f先给countable menu，再消费实际cores/labels/colors/w；它不生产这些cores。

### 6. 未闭合边与执行状态

真实共同numeric/raw election→rank≤2与短唯一→实际baseline corank≤1及长度≤d基本表→countable rank hosts→eligible d色cores→实际(M2)→共同buffers/copy partitions→实际detector与全角Γ满秩，是必须保留的依赖次序。Interfaces中的BaselineCorankAtMostOne和ProtectedCopies是Prop定义，不能作为已生产结论计数。原#3 G02–G04及原#4 C02.4/C03实际producer继续归原owner；无新claim。

本轮数学复核未发现不可修补反例；结论不关闭Theorem1。实际Lean/Lake/type/axiom命令数为0，AH39四候选仍为未编译文本。当前原执行器仍离线，最近root检查为2026-12-06 05:03:45 UTC，创建进程前HTTP502。原三直属继续，不启新团队、孙代理、分支或自动任务。