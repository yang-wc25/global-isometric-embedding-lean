# 用既有 Schur 图和核图核对第 1921–1923 行的两个局部输入

本票给原 P03.01.c、P03.02.b–c 复用。项目固定在 8b71041425718dd95b0fa25608e907258570cabb，globalEmbedding 固定在 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b，原论文仍为 60a95780c6dbbfca98a43b67b6837965cf17ff1d。没有新定理体或原生运行。

## 用同一 D 的既有公图得到 πψ=id

在指定符号的 D 内取射影仿射图 ℓ(u)=1。以真实高点 u₀ 为中心，角参数空间 E=D∩ker ℓ，代表写 u₀+x；dim E=k−1。把同一真实 pencil 写成 L₀+Δx，其中 L₀=M(u₀)，Δ 仅含 E 的合法变化。高点余秩 j 和受限 Schur 微分满射必须来自原 P03.01.a–b；满射若已在同中心更小测试平面的角切空间上证明，可经其线性包含推至 E。假设只给全 X 上的满射则不够。选真实核、余核的实基并以有限维坐标表示实际算子即可。

1. NewBatch01/Continuation/PencilSchurBlock.lean 43–63、70–76 的 actual_pencil_schur_data 给 Kⱼ(x)=eⱼ(rankQSchur L₀ (L₀+Δx)) 的中心值零、解析性和真正导数 eⱼ∘normalBlock(L₀)∘Δ；actual_pencil_rank_eq_add_schur_matrix_rank 给同一原算子的精确秩分解。以受限满射调用 NewBatch01/AnalyticSubmersion.lean 44–53 的 exists_analytic_submersion_chart。返回 A、φ、ε，且在整目标球内 (Kⱼ(φ z),(A(φ z)).2)=z。Kⱼ 的方程、坐标补与局部逆来自同一次调用。SignedPencils/P04/SchurFamilyLift.lean 16 的二维开口族只使用其第一分量。
2. 从高点移至 exact-r 点时，在球内取 H*=δ diag(I_{j−r},0ᵣ)，j=r 时取零，令 x*=φ(H*,0)。取 δ 足够小，留在同一可逆枢轴和避开原例外集 Aₑₓ 的邻域。原 pencil 的秩变为 (n−j)+(j−r)=n−r。对球上恒等式 Kⱼ(φ(H,0))=H 在 H* 求导，得到 DKⱼ(x*) 具有实际右逆 v↦Dφ(H*,0)(v,0)。链式法则消去固定的可逆坐标 eⱼ 后，得到 fixed-reference Schur 导数在同一 Δ 上满射。NewBatch01/SchurNormalTransport/Transport.lean 11–18 的 surjective_normalBlock_comp_of_surjective_schur_fderiv_comp 于 L*=L₀+Δx* 给 normalBlock(L*)∘Δ 满射。这一声明允许任意参数空间和同一 Δ。RecenteredSchur/Physical.lean 14–30 的全环境版本使用到全体物理协向量的坐标等价；这里保留原较小 D。
3. 改中心至 u*=u₀+x*，同一 affine pencil 严格等于 L*+Δh。将第 1 步的两个公定理用于此 r 阶几何数据，记结果为 Aᵣ、φᵣ。实线性投影 π₀(h)=(Aᵣh).2，ψ(y)=φᵣ(0,y)。在 O={y:(0,y)∈ball(0,εᵣ)} 逐点取库中同一等式的 fst、snd，有 Kᵣψ=0、π₀ψ=id。O 为含零开集，ψ 在 O 解析。源端逆芽再给原零水平集在中心附近的反向覆盖。缩 O 使全片留在同一 D、原符号及真实枢轴开域，则真实代表 u(y)=u*+ψ(y) 的余秩恒 r，且其切向单射由 π₀Dψ=id 得到。自由坐标数由受限导数满射给出 dim ker DKᵣ=k−1−r²。
4. 在上述固定射影仿射图中用 π(u)=π₀(u−u*)。π 未必是起初坐标中的分量投影，但每个分量都是原 D 仿射坐标的一次实多项式，可直接用前票的分支坐标环消去。于是 π(u(y))=y，无需额外给定坐标图或假设自由坐标恒等。仍须由原上游把实际 B∩PD 的各仿射分支及其维数界送入消去步骤。任意仅光滑的观察映射一般不能充当这里的代数坐标。

## 常秩核截面可直接用同一固定参考图

设旧失败集在 O 内包含非空开片。在该片取当前评价 T(y) 秩最大的位置 y₀，B₀=T(y₀)。两处实际评价分别为旧左空间 H→X* 的 Q↦Q(u(y),·)，以及 X→(W′)* 的 b↦[Q↦Q(u(y),b)]。两者都由前步解析的 u 与固定双线性原表组成。GE 的 rankQ 系列要求值域是有限维实内积空间。如值域只给出实向量空间，选定实基后送入同维 EuclideanSpace。如此取值只改行坐标，逐点保留真实核、秩以及方程为零的条件。

- RankQSchurDifferential.lean 67 的 rankQBlockA_eventually_isInvertible 在 B₀ 的算子邻域成立，沿 T 的连续性拉回 y₀。RankQSchurRank.lean 125、136 给 rank T≥rank B₀，以及等秩等价于 rankQSchur B₀ T=0。由 y₀ 在假设的坏开片上的极大性，缩小到该片的开邻域就有等秩与真 Schur 余块为零。不必另假设整个失败集已给常秩分层。
- 对任取 k₀∈ker B₀，令 k(y)=rankQKernelGraph B₀ (T(y)) k₀。RankQSchurRank.lean 46、50、72 直接给 T(y)k(y)=0，及固定投影 Πk(y)=k₀；由 RankQSchur.lean 68 的参考 N 块为零，k(y₀)=k₀。在上述开域，该表达式是 k₀ 减去固定截面作用于 A(y)⁻¹N(y)k₀。Transport.lean 40–46 的原证明直接用块的光滑性和 hA.contDiffAt_map_inverse 得到同一表达式的光滑性。该段 hgraph 是局部 have，复用其原有块公式即可；无需增加公开核丛等价或重新校核余行。
- 旧左取 k₀=Q₀≠0，再选 χ∈(ker B₀)* 使 χ(k₀)=1，故 λ=χΠ 在 H 上有 λ(Q(y))=1。这给前票所需的一维归一和 λ(DQ)=0；h=0 时此失败集为空。旧弱取不与 u(y₀) 共线的 k₀=b₀，可由 dim ker B₀≥2 选择。同一图给 b(y₀)=b₀ 以及整环境芽上 b(y)∈ker T(y)，可直接交给 P03/KernelStratumTangent.lean 35、55、73。两分支都允许 B₀ 秩为零。

因而可在原节点内部只消费“同一指定 D 上的真实高点、真实受限横截性和实际 B 的切片界”，以既有局部等式支付自由坐标与两种核截面。本文未生产前两次参数选举、射影束高点或 B 的同场维数证明。核图的无内点应用只解决同片选 u，不替代原 P03.02.b 的全局坏集维数合同。

新核对的本库四份原件在 primary-sources-proof/CriticalEmbedding/NewBatch01/ 下。GE 的 RankQSchur、RankQSchurRank 原件在 primary-sources-root/globalEmbedding/src/Upgrade/Upgrade/ 下，RankQSchurDifferential、RankQLegalSchurDerivative 在 primary-sources-proof/globalEmbedding/src/Upgrade/Upgrade/ 下。
