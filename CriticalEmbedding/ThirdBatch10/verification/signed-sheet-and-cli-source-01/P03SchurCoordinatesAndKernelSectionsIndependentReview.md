# P03 同一受限角空间的 Schur 自由坐标与核截面独审

独立审查员核对 P03SchurCoordinatesAndKernelSections.md，6137 B，Git 52d685513392928e81104ff64aacf778acc89627，SHA-256 90c9a321b88bb6e963e7e9638e3b3af863ac6fd1afe04b75b5b63b5b66e30c04。复读本窗固定的 NewBatch01/AnalyticSubmersion、Continuation/PencilSchurBlock、SchurNormalTransport/Transport、RecenteredSchur/Physical 与 globalEmbedding 的 RankQSchur、RankQSchurRank、RankQSchurDifferential 原件。项目 8b710414、globalEmbedding 3f5c2a6b。新票不在 f87d5d9f 既有发布包。

一、真正使用 E=D∩ker ℓ 的同一 Δ。满射若只在整个环境成立，不能限制回 E。目标球恒等 Kⱼ(φ(H,0))=H 和旧枢轴处 Kⱼ 可微，才允许在 H* 求导得右逆；j>r 时取足够小且非零的 δ，j=r 时取 H*=0。φ(0)=0 与连续性使原枢轴与已避开的闭例外仍可保留。原 rank 分解为 n−j+rank H*=n−r。Transport:11–18 保留同一 Δ，移至新的真实 normalBlock。RecenteredSchur/Physical 的全物理协向量等价不能直接用作较小 E 的前提。第二次图返回的目标球恒等给仿射 π(u)=pr₂ Aᵣ(u−u*) 和 π(u*+φᵣ(0,y))=y。源端逆芽及 (Kᵣ(h),π₀(h)) 入同一球，给中心附近的反向覆盖；最后的入球可由连续性缩小。方阵余秩 r 的目标有 r² 实维，故自由维为 k−1−r²，π 各分量确为原仿射坐标的一次多项式。

二、各自假设失败集含相对非空开片，在片内取评价 T(y) 最大秩点。以 B₀=T(y₀) 为参考，由原枢轴邻域和秩加法得下界，开片内极大性给上界，故真实 Schur 余块恒零。固定 k₀∈ker B₀，RankQSchurRank:46、50、72 给整邻域的实际核向量及 Πk(y)=k₀，RankQSchur:68 给中心 k(y₀)=k₀。块与逆的光滑性证明可复用 Transport:40–46 的局部论证。无需全域选取子丛；对矩形评价先给有限维值域选欧氏坐标，秩和核零式原样保留。左侧选 χ(k₀)=1，固定 χΠ 后可微分恒等；弱侧在核维至少二时选 b₀ 与同一 u(y₀) 不共线，再对实际局部核截面微分。两项都建立在假设有坏开片，不能直接对任意薄分层求环境导数。

这两项局部复用通过。真实指定符号的高点、受限横截性、B 在同一射影切片的维数，以及原 P03 全局选择仍由相应原节点供给。本次仅核数学和既有源码，不产生新的形式证明或原生回执。
