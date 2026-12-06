【新增 B01 续租与只读复用交接｜完整 B̂、角向正规满射、同一高中心到实际普通族】

本条无新认领、无新增 Lean 名称或正文。仍为原三直属、无孙代理；原 #5 Stress、#6 SignedPencils、#7 Installation、#2 Reference 的生产者归属不变。B01 的 AH39 四份候选仍仅为未编译文本，执行恢复后按原冻结合同继续。

基线：root 已远程核对 main 8877b8baf671d4dd63861a22fe93174ee8357e27，完整550条Issue ledger至7451413425；按有序(id,body)数组JSON的SHA256为08a605775d4f26a9420c9402a0336255447e9ff816363e327672804753a67096。本条的源论证固定在论文60a95780、TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab，Lean引用均固定上述main；Mathlib固定56a00585。远程读回不冒充本地同步或Lean验证。

### 1. 完整行与真实核：直接复用，不增加包装

令S为全应力空间，H:S→T为held行，A:S→E为全空间上的residual行；W=ker H，C=A|W，K=ker C。论文1927的B̂=(H,A)作用于S，AH38的j:S≃Sym²V不能把S换成维数2n−1的W。三个维数分别为N=n(n+1)/2、2n−1、n。

- [Stress/KernelSurjectivity.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Stress/KernelSurjectivity.lean#L63-L81) 的 ambientCompression_restrict 保留同一系数场A、mask、角；surjective_held_ambientCompression_iff 精确给出全行满射 ↔ held满射且实际compression满射。原G04与Stress提供实际两项，取.mpr即可。
- [NestedKernel.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Foundations/Phase1/NestedKernel.lean#L21-L46) 的 nestedKernelIsometry 把(C.domRestrict H.ker).ker送到(H.prod C).ker，正向保留同一个v.1.1，且不需满射。族版本NestedRows.joint_surjective在151行。若需要全S中的字面子模等式，固定Mathlib的LinearMap.ker_domRestrict、Submodule.map_comap_subtype、LinearMap.ker_prod直接给出K.map(W.subtype)=ker H⊓ker A=ker(H.prod A)。
- [JointRowBundle.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Foundations/Phase1/JointRowBundle.lean#L93-L123) 的 jointHilbertPrebundle / jointHilbertRows_contMDiff 已从两组真实光滑行给出WithLp 2目标模型；不要对原max范数产品凭空安装Hilbert实例。[KernelRank.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Foundations/Phase1/KernelRank.lean#L50-L84) 已分别处理full/held/residual核维数，保留各自实际满射前提。

原P04的 [existsUnique_physicalNormalLift](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/SignedPencils/P04/PhysicalDerivative.lean#L49-L93) 已从同一完整B̂、真实局部核等式及其导数给出唯一e_b和 -read(dQ k)=⟪e_b,dB k(Q x)⟫。限制到W后held项消失；在实际正交held/residual分解与C满射下，残余分量表示的泛函由唯一性就是weakReading。代数接口不把近似安装行变成与参考行逐字相等。

已读源码blob：KernelSurjectivity c3722abbfa214e303b9342bad9dbd2b2f817078b；NestedKernel f6dad271e8db9edf32d10c9bc77006fe4b972cae；JointRowBundle 2bbca3afb787d307d460358ed7831d303b39fe68；KernelRank 32cf3de859f485ea04828caf9cc2e796ab37324b；PhysicalDerivative 7700a8f24aa1c2fea2845b52abe2543eb75fc692。

### 2. 论文角向读数怎样支付AH38的hn

固定同一个j、B̂=B(p₀)、ξ₀=e(1,0)。令L=mixedStressRieszPencil j B̂，A₀=L ξ₀，R=ker A₀，U=(range A₀)ᗮ；Tη=rankQNormalBlock A₀ (Lη)。AH38的hn恰是Function.Surjective T，绝不是“coeff参数能任意移动K”或“右核恰相等”。

[PhysicalPencil.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/NewBatch01/Continuation/PhysicalPencil.lean#L25-L51) 把原M:X→K*经固定中心Riesz变为L，并证明每个角的真实右核相等。[B06 mixedStressRiesz_left_reading](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/NewBatch06/MixedStressLeftReading.lean#L13-L46) 同时给出内积读数与左湮灭判定。故原owner识别完整左核与U、完整右核与R后，可取任意基Q_a:U、b_t:R；没有正交假设。仅有一组各自湮灭的向量仍不等于完整基。

给任意F:R→L U，把目标有限表取m_at=⟪Q_a,F b_t⟫。由论文同中心受限角读数的满射，选η使Q_a(η,b_t)=m_at。固定Mathlib [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L640-L644) 消去正规投影，加B06左读数，得到⟪Q_a,Tη b_t⟫=⟪Q_a,F b_t⟫。[InnerProductSpace.ext_inner_left_basis](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Dual.lean#L113-L121) 逐t给Tη b_t=F b_t，再用[Module.Basis.ext](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Basis/Defs.lean#L314-L318)给算子相等。此路线无需另造Gram逆或GL包装；也不能把非正交Q_a的内积裸当作toMatrix坐标。

若已在测试子空间上onto，包含映射的见证直接给全角onto。然后[ProjectivePencil.surjective_affine_tangent_of_radial_zero](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/NewBatch01/Continuation/ProjectivePencil.lean#L20-L29)删去径向；径向为零来自A₀在自身核上为零。源中的P_char是实际β_i的张成空间，不是材料参数或torus角坐标；额外P-test若不含ξ₀，不可自行添加包含假设。

这是一条逐源核对的复用方案，尚未把原#6的实际选点、双核基、同一B̂识别与角向onto输入形式化。PhysicalPencil blob2d9bb07c1d77c1c5a618f1af993ea20fecd93c24；B06 blob11e511468d21b8ce929d383ec3f74ab3cf31975d；ProjectivePencil blob87ee75fd60817d830ffd9b312eb66f101a94a7ae；Mathlib Projection/Dual/Basis分别1f9a1368d958f5ce489b4434bf195531bd516f36、cd302fa7a3761508b300b74c960e386a852019cb、2ee7891416af36057024358ad90b421b1a96e5db。

### 3. 实际角向满射与选点：数学复核通过，生产者仍开放

[1564–1617](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1564-L1617) 首次系数选举先有同一固定能量sphere族的value/derivative自由度，但δK任意并不单独给角向T onto。论文另作坏分量维数估计：在共同mark z=(x,pulse,torus)上，把复杂方向/失败见证先投影，再对real-defined构造集做分层、按纤维参数化并应用Sard。满射结论是在A外的实际角上，且包含全角与P_char两个测试。不能把“联合参数满射”改写成“每个角都好”，也不能遗漏先消去复杂见证的步骤。

[1916–1923](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1916-L1923) 对同一最终K中的被测试单位应力τ和指定符号，先在严格定号实k平面D中选泛型切片；P02只产corank≥r。A外真实Schur submersion给rank(j−r)小值，才得exact-r实点。实r-sheet在PD内维数k−1−r²，而B的实点维数至多k−r²−2，故能沿实际实sheet避开B；不需不可约性。随后避开先前left/weak低维坏集、再取真实非零minor的右pair。定号τ不是所选左核Q_a。

[1948–1959](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1948-L1959) 第二次选举须在同一个小参数球内再次排除第一次的零测坏集；两个独立稠密集合不足。exact high corank不是旧固定角上的开条件，应按同r² pivot方程续高锚。再开rank(r−2)小Schur块得到ordinary doubles，开量可任意小；释放其余全部射影坐标后才得到维数n−5的ambient ordinary host。只在定号D内做restricted host不能替代论文的全角二次测试。

当前[SignedPencils/dependencies.json](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/SignedPencils/dependencies.json) blob4fe9af42391069b75c6df61ec550a899a68921a5仍将P01.01.b、P01.05.a–c、P03.01.a–c、P03.02.c、P04.02.c列为未证。P04.03.b是partial_kernel_checked，已有exists_smooth_schur_family_lift，但同选左右平面、真实角运动和physical floors仍有独立producer缺口。B01不接管这些节点。

### 4. AH38对实际变化的正确量词

[AH38真实头和输出](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/NewBatch01/NativeOrdinaryFamily/Reference.lean#L67-L128)，blob5635bce51cd6b391aaaef33f7e504af9e0831922：hcorank和hn只在p₀、ξ₀提出；先给同一高图U₀，再对任意选定θ∈U₀且κ(p₀,θ)=2给H、Ψ、z₀。随后同一ψ(p,z)在实际B p的ordinary方程上唯一解回Ψ读数，κ(p,ψ(p,z))=2。不要求所有p有κ(p,0)=r。

因此固定参考完整记录调AH38一次，再由实际低阶记录落在所得U中，specialize同一ψ即可继续普通点；无需在每个实际B上重新假设旧高角余秩96。原#7仍须提供实际完整shape、共同图域/光滑族、真实低阶/材料一阶比较以及p_phys∈U。若以full shape作为记录投影，记录方向δB与实际材料方向的链式导数仍须区分。AH39仅搬运移动应力chart并保留dB−B₀dJ，不生产这些几何/定量输入。

### 5. 参考构造的不可定向复核

root与独审重新核对[95–174](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L95-L174)：ambient orientation给o(ν)≃o(TM)，故简单零点的相对符号和同伦不变量有定义；奇n用−s得e=0，一般n由推离自交的奇偶性只得e偶数。偶n非定向ν的原Euler数可非零。文中改变ν⊕1的单位截面N→N′，新垂直丛的盘内指标改变±k(1+(−1)^n)，以k消去偶数e；无需N′同伦于N。异号零点必须在同一分支内配对，随后两次消线剩余秩2n、2n−1都>n。紧源分支有限，分别构造拼合；空源取空证人。这与原Reference [L14–L29](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/8877b8baf671d4dd63861a22fe93174ee8357e27/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md#L43-L62)边界一致，未发现不可修补漏洞，也未把这些拓扑输入算成Lean已证。


### 5a. 立即登记一处可修补措辞：H2的精度上界只在终点要求

独审及root核对[H2第295–315行](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L295-L315)：第314行“strict inequalities throughout”若包括中间图缺陷<ηg′，则不成立；初始D≥c₁A²g′，而η可任意小。精确修补是：中途保留严格短性与浸入性，最终一步才要求H2的η上界。总误差≤σc₁A²/4，σ=min(1/4,η/(4c₂A²))给最终缺陷下界3σc₁A²g′/4>0，上界5σc₂A²g′/4≤5ηg′/16<ηg′。固定有限项数、O(A)振幅及额外费用≤A给同一CA的C¹距离界；高阶导数可依赖η。实际H_A须光滑，论文2093的H5明确满足。此修补不改变最终H2或Theorem1，无反例或致命结论。原Reference/Installation归属不变；另继续独核2242–2247所列h₀的共同比较类一致性，不能把该一致性由H2本身推出。

### 6. 实际状态与继续路线

最新同一执行器手动pwd检查04:26:07 UTC仍是创建进程前HTTP502；没有Lean退出码、没有新的build或#print axioms。AH39 producer/A1/A2/A3 canonical均未进入main；四候选全部未编译。最后实际通过的本窗正式发布仍是AH38 a69a9658，不能用本轮只读审查增加已闭合数量。

外来B10增量e33b4a58→8877b8ba已由root与独审完整读回：5新增文本/docs共39898 UTF-8B，10879→10884 blobs，10879旧项path/mode/type/size/SHA全保留，无他人Lean改动或本窗文件覆盖。AH39-A3 e33b4a58的发布后两份回执保留待下一适当受审更新归档，不回填为发布前证据。

继续同一任务：原执行环境恢复后先按共享单层锁实编AH39 producer及三个consumer，再做独立前缀、完整类型、真实#print axioms及显式/default Lake门；离线期间继续核实际低阶数据与模型的接线、H2和慢数据选择顺序。Theorem 1仍OPEN；以上交接不是停止点。