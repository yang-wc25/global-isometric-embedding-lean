【新增 B01 只读衔接/续租｜同一次两宽度抽样、实际Hessian、LLL与后选均值】

接续7451611221与7451729622。仍无新认领、无新公共名、无新Lean正文；原#6/P05、原#8/Q02–Q03、B07/B08边界保持。root及原三直属已逐式核对论文2739–2927、3081–3099、3195–3250；本次不是这些实际producer的Lean闭合。

### 1. 同一全行列式上的两个方向

在预先确定的材料参考z、完整determinant frame上，设p_z(ξ)=det M_z(ξ)。选两不同的幸存净标签；先合并同标签重复的整数重数，令w_*为最快幸存波长、ρ=w₂/w₁=h^{2β}、c_i=m_iw_*/w_i，则ρ≤|c_i|≤4。齐次最高总次系数精确为
[α^{n−2}(α′)²]p_z(k₀+c₁αu+c₂α′u′)=c₁^{n−2}c₂²D²p_z(u)[u′,u′]/2；
冻结的k₀不会进入这一系数。[2853–2871](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2853-L2871)。

第一个u的实际普通Schur表示p=g detS、S(u)=0给
D²p(u)[v,v]=2g(u)det(DS_u v)。
同一紧保护区若|g|≥g₀>0、DS_u v=I₂且‖v‖≤M，则单位方向给至少2g₀/M²。或者在共同物理frame证明Hessian系数范数连续且逐点非零后取正最小值。再计第二张host坐标的实际换基界，才能对第二个独立u′调用AH38的归一化quadratic estimate。不能以u′=u替代，也不能把某个pivot Schur行列式的Hessian直接当成full p的Hessian。

原公开[SCHUR_JET_REUSE_HANDOFF](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/CompactParametrix/SCHUR_JET_REUSE_HANDOFF.md)，blobd9dba84279119d30ccd55710e54aa996f2f1257e，已保留这条责任：P05.02.a产实际full two-jet，Q02.04识别同一抽样多项式的系数。其旧快照末段称“working/absent”的B01 SchurScaling和SchurNormalTransport现在已在main；这不消去上述实际two-jet输入。无需新Hessian或Schur包装。

### 2. 面积界只在同一个实际事件上合并

取t=h^{η/2}，角坏集宽Haar测度O(h^{sη/2})；在余下角对上，径向最高系数≥cρ^n h^{η/2}。以阈值Cρ^n h^η调用两径向插值界，得面积O(h^{η/(4n)})。合并两不同标签各一份联合密度h^{-d_vσ}，取c_*=min(s/2,1/(4n),1)，才得C_P h^{c_*η−2d_vσ}。单标签的无限整数分母全部合成一个坏事件：每j仅O(j)个相关i，区间宽2h^ηj^{-3}，真实比值submersion切片给C_Ph^{η−σ}。[2846–2894](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2846-L2894)。

可直接复用：
- AH38：NativeOrdinaryFamily/Reference.lean，blob5635bce51cd6b391aaaef33f7e504af9e0831922；同一ν、紧材料集、host-coordinate Haar上的全部单位二次型。
- [B07 volume_partialEvalBivariate_sublevel_le_uniform](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/NewBatch07/Sublevel/UniformRadialSublevel.lean#L18-L38)，blob64389371b8df67be7920c7c72b0bc7bacfc3e15c：真正给totalDegree≤n、i+j=n、指定最高系数c>0后，对所有冻结tail和t的两径向面积，指数1/(2n)。代入上段c,t才产生η/(4n)。
- [map_restrict_withDensity_affine_le](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/NewBatch07/Sublevel/AffineDensity.lean#L20-L27)，blob641ac18afd8b8a762ff0bf16b842fa7c4b97e180，和[prod_measure_le_of_section_le](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/NewBatch07/Sublevel/Boxes.lean#L17-L24)，blob78f18ee38a7555ece329753a473ae08de9fbdf8c：分别价格一标签的完整angle×radius坐标律和同一可测事件的截面积分。host坐标Haar不是ambient covector空间的Lebesgue。不同标签可取product，单标签内的角和半径无需独立。
- B07的ScaledRadialSublevel/ExceptionalSections/IndependentStrata/MixedSublevelPower在本次完整树仍无公开生产文件；不把计划名当可import的已证API。

### 3. 实际全支撑与正确事件依赖

物理label=(来源chart,site,window,width,cubature stratum)，不同label独立；换观察图、共轭、同标签重复必须读同一随机坐标。每个mixed事件事前命名最多四叶signed tree和确定性reference，包含可能最终空support的tuple。不能按抽样结果临时决定事件表或reference。取消叶仍计入祖先cluster，以覆盖pure response扩大后的support。

cluster直径R_cl=O(d₁h^{-ν})。到reference的低记录延续成本O(R_cl/b)，固定已抽真实标量相位的梯度移动成本O(R_cl)；w_j=d_j²让chirp的最快单位梯度无额外1/w_j。加真实chart Hessian与一次容许h^{-σ}损失，总O(h^{γ−ν−σ})。条件γ−ν−σ>2nβ+η使它为o(Δ)，Δ=ρ^n h^η；预留两倍nominal margin即保全support，无须另对每个连续点建事件。[2896–2908](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2896-L2908)。

最细mesh=d₂h^δ=d₁h^{β+δ}，故同簇label数≤C_P h^{-n(β+δ+ν)}。原2481–2504的固定有限物理图册、同尺度规则细分、共同padding及有界窗口数是计数依据；只给抽象pointwise overlap不足。B08 [nativeGrid_ball_card_le](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/NewBatch08/NativeGridCounting.lean#L33-L39)，blobf03fb1c984d70f325b3460de29acb1ed537d3522，已给单张真欧氏格的(2R/a+1)^n。所有共享label的树、参考站点、符号、类型给原保守D≤C_P N_loc^{12}，不依赖总s-chart数。

[finite_local_lemma_avoidance_of_coordinate_incidence](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/CompactParametrix/FiniteLocalLemmaIncidence.lean#L14-L28)，blobf0b9dfcf5bbca76d23e75b53962ba4807b21b446，已从raw独立σ域、事件坐标集合L_i及反向事件清单H_a构造邻接，证明和整族非邻居的联合独立，再给同一law的正avoidance质量。若有实际较紧D，可用[finite_local_lemma_avoidance_of_exp_mul_lt_one](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/CompactParametrix/FiniteLocalLemmaExp.lean#L14-L26)，blob1e3058fcba4731a0b2624e365d91d5b9a43044ce。pairwise独立不够。原#8仍须供真实label族、事件可测性、各概率以及H_a计数，不能以generic LLL本身代替这些输入。

代入概率，所需严格指数为
min(η−σ,c_*η−2d_vσ)−12n(β+δ+ν)>0。
先取S,L，再取η兼顾3200的η+2nβ<g₀/4和3225的C₁η<e*/8，然后β=δ=ν=σ足够小，可同时满足3230–31。每个有限操作的全事件集有限，正avoidance质量即可；无需一个对总图数统一的成功概率下界，也无需跨整个无限迭代复用一个样本。

### 4. 后选均值是确定性，不添加“浓缩事件”

先按固定归一化球的目标律选矩向量和strata，使每个合法节点tuple都能在抽样后解正的精确矩权。各stratum的proposal law仅用于坏事件概率，不得用proposal均值替换目标矩。已有[PositiveMeanFiniteSupport](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/CompactParametrix/PositiveMeanFiniteSupport.lean#L13-L23)，blobb088b5d034ba4bf61bcde067de9408c005e49a3d，及[NORMALIZED_CUBATURE_REUSE_HANDOFF](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/CompactParametrix/NORMALIZED_CUBATURE_REUSE_HANDOFF.md)，blobd2c6d2ecdc150efac1371b0ba0be4104979baba2，已列出实际球律→单项式满张成→有限节点→每tuple正权的直接复用途径；实际monomial实例和精确moment仍待Q02.02。

固定一次两宽度共同成功tuple后，先在固定site取观测导数，再做角Taylor精确矩和translated-grid Fourier估计。原3081–3099给C(h^{(P+1)σ}+h^{Nδ})，对每个满足给定导数表的t同时成立。因此由旧样本算E₄₀，再将−E₄₀/A₀交给已选细网格是允许的，不需要E₄₀与旧样本独立。这里没有第三组Hoeffding/均值浓缩事件。[3081–3099](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3081-L3099)。

[Correction ledger](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/Correction/Phase1/dependencies.json)，blobd2ba25ba36f23766fbb719799f6be8161bcbebd2，Q02.02–05、Q03.05仍为proposed_not_integrated。原SignedPencils [P05.02.a](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/a672aa06be69413903c51074d59e525d337160f2/CriticalEmbedding/SignedPencils/PROOF_BLUEPRINT.md#L298-L305)，blob59332a953d3320deb921f4e890d99cf8985f8fcd，仍留真实determinant two-jet责任。本条不改变任何状态。

最新原执行器手动pwd于04:45:50 UTC仍在创建进程前HTTP502；本轮Lean/build/type/axiom均0。AH39四候选仍未编译。原三直属继续Gaussian/finite transport以及每次inverse损失与output grade的核查，原任务持续，Theorem1仍OPEN。