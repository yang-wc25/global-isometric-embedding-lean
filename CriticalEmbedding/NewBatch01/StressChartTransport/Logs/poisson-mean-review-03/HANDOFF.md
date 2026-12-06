# Q03.05：原生格点均值比较的有限导数接线

## 状态、来源与边界

本记录属于新增批 #1 的只读复用与独立审查交接。原 #8 继续持有 Q03.05 及实际 primary、强度递推、站点集、共同样本和物理均值的生产路径；B08 继续持有已认领的格点、观察核和映射图接口。本记录不新认领节点，不新增 Lean 公共名称，不修改上述路径。

论文固定于 [60a95780c6dbbfca98a43b67b6837965cf17ff1d](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex)，正文 blob 为 c823daa54a9eac94ac2c2fc5926082c84ab415ab。项目源快照为 d769577b2b53cfdacf1d600d1223a4de02b23c35，Mathlib 为 56a005855ea17e0b0958f73ec801ae140b0a1679，上游 global-embedding-lean 为 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b。精确源码身份见同目录 SOURCE_EVIDENCE.json。

这里证明并复核的是数学接线和已发布源码的适用合同。当前原执行环境不可用，最近轻量检查在 2026-12-06 06:22:22–06:22:28 UTC 返回 HTTP 502，进程未创建。本次没有 Lean/lake/type/axiom 命令结果；没有新的已验收 Lean 证明。AH39 四份候选保持 UNCOMPILED，B01 最近的已验收证明仍为 AH38。Theorem 1 及其实际端到端实现仍 OPEN。本记录没有发现不可修补的论文反例。

## 1. 保留同一物理核、原生中心测度与格胞质量

[原文 2968–3024](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2968-L3024) 的对象为完整复速度 L 产生的

\[
K(z,\theta,x,Y;d)=\tfrac12\operatorname{Re}(\bar L^tL).
\]

真实观察图、振幅、标架、连接、重建和截断导数全部包含在 K 中。真实速度自乘的另一半是带双倍载频的项，不能混入此中性均值。强度 t(z) 是该窗口在同一中心的标量，供其所有角向分层共同使用。

记 \(\varepsilon=h^\delta\)。原生中心坐标中的站点为 \(z=o+d\varepsilon k\)，每站的空间质量为 \(\varepsilon^n\)。连续中心测度是 \(d^{-n}dz\)。代入 \(Y=(x-z)/d\) 后绝对体积因子 \(d^n\) 抵消，而格点可以通过 \(k\mapsto-k\) 重索引成 \(s+\varepsilon k\)。这里不对平移 s 求导。

论文 3068 行的 t 是有限递推产生的强度函数／窗口向量；3103 行另外使用的标量 \(t=\sqrt h\) 不参与本节的空间求积估计。

## 2. 固定中心观察导数与代入后的中心导数

取固定归一化角变量 u，参考概率律 \(\nu_0\) 固定。实际角图为 \(\Theta(z,u)\)。若还需在同一观察纤维中表达张量，把该实际线性运输和外观察截断记为 O；已包含在 K 中的因子不再重复乘入。把确实出现的中心密度或中心截断因子记为 \(J_c(z)\)；在原生 \(dz\) 坐标中，坐标 Jacobian 本身为一。

为避免任意离开物理对角线的延拓，直接使用
\[
\begin{aligned}
K^\circ(z,u,Y')&=O(z+dY')K(z,\Theta(z,u),z+dY',Y';d),\\
G(z,Y')&=t(z)J_c(z)\int K^\circ(z,u,Y')\,d\nu_0(u),\\
F_{\alpha,x}(Y)&=
 [\partial_{Y'}^\alpha G(z,Y')]_{z=x-dY,\;Y'=Y}.
\end{aligned}
\]
在固定中心 z 上，\(\partial_{Y'}^\alpha\) 就是实际的 \(d^{|\alpha|}\partial_x^\alpha\)。此时强度和该站点的角数据保持固定。完成角向求积替换后，才使用这个平滑角平均剖面。

对多重指标 \(\beta\)，真正的链式法则是
\[
\partial_Y^\beta F_{\alpha,x}(Y)
=\sum_{\lambda\le\beta}\binom{\beta}{\lambda}(-d)^{|\lambda|}
 [\partial_z^\lambda
  \partial_{Y'}^{\alpha+\beta-\lambda}G(z,Y')]_{z=x-dY,\;Y'=Y}.
\]
此处 \(\partial_z\) 保持 \(u,Y'\) 固定，是同移中心导数。它包含实际角图的中心变化，也包含相应的观察坐标、密度、截断和重建变化。写回独立的 z,x,Y 变量时，固定中心观察导数为 \(d\partial_x+\partial_Y\)，代入后的导数为 \(\partial_Y-d\partial_z\)；两套描述一致，不能重复计算同一个观察导数。

一次中心导数命中 t，连同前面的 d 付 \(d/\ell\)；命中慢几何系数付 \(d/b\)。原文使用 \(d\le\ell\le b\)。根据 [2810 行](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2808-L2810)，在固定归一化变量 u 下微分实际角图，不产生逆收缩因子 \(h^{-\sigma}\)。

观察阶 \(|\alpha|\le l\)、空间导数阶 \(|\beta|\le M\) 需要同一个已组装核至 l+M 阶的中心／形状混合导数表。底层原始几何 jet 还须支付有限 primary 深度、系数重建和实际速度所需的有限附加阶数；不能把 l+M 误报成原始几何输入的全部阶数。

角向 Taylor 误差另使用固定中心的 P+1 阶角导数与 l 阶观察导数。正权重及其质量一给逐站余项界，然后用 B08 的绝对加权格点和求和。这个分支只读 \(\|t\|_\infty\)，不额外要求 t 的 P+1 阶导数。对选中随机节点和权重的中心导数始终没有需求。

## 3. 可直接从一维 Poisson 公式推导的多维估计

令 \(n\ge1\)、\(N\in\mathbb N\)、\(m=N+2\)，并置 \(M=m+n-1=N+n+1\)。设 F 是有限维实张量空间 E 值的 Schwartz 函数。对任意 \(\varepsilon>0\) 与任意 \(s\in\mathbb R^n\)，定义

\[
Q_j f=\varepsilon\sum_{k\in\mathbb Z}
 f(\ldots,s_j+\varepsilon k,\ldots),\qquad
I_j f=\int_{\mathbb R}f(\ldots,y_j,\ldots)\,dy_j.
\]

取 \(\partial_S=\prod_{i\in S}\partial_i\)。有准确的有限导数界
\[
\boxed{\;
\left\|\varepsilon^n\sum_{k\in\mathbb Z^n}F(s+\varepsilon k)-\int F\right\|
\le C_m\varepsilon^m
 \sum_{j=1}^n\sum_{S\subseteq\{1,\ldots,j-1\}}
 \varepsilon^{|S|}\|\partial_S\partial_j^mF\|_{L^1},\quad
 C_m=\frac{2\sum_{r=1}^\infty r^{-m}}{(2\pi)^m}.
\;}
\]
所有常数均与 s 无关。右侧每项总阶 \(m+|S|\le M\)。这是不可分离函数的估计，不假设 F 为一维函数的乘积。对 \(0<\varepsilon\le1\)，同一有限表给 \(O(\varepsilon^{N+2})\)，从而给原文需要的 \(O(\varepsilon^N)=O(h^{N\delta})\)。额外的两次幂仅是此选定证明的余量，不改变论文所声明的误差目标。

### 3.1 一维抵消及缩放

对 \(g(u)=f(s+\varepsilon u)\)，已有的一维 Poisson 公式在单位格点、平移零处给
\[
\sum_{k\in\mathbb Z}g(k)-\int g
  =\sum_{k\ne0}\widehat g(k).
\]
固定 Fourier 约定为 \(\widehat g(\xi)=\int e^{-2\pi i\xi u}g(u)\,du\)。在非零频率分部积分 m 次，并用 Fourier 积分的范数界，得到
\[
|\widehat g(k)|\le(2\pi|k|)^{-m}\|g^{(m)}\|_1.
\]
正负频率各贡献一次 \(\sum_{r\ge1}r^{-m}\)，该和因 \(m\ge2\) 收敛。缩放满足
\[
\|g^{(m)}\|_1=\varepsilon^{m-1}\|f^{(m)}\|_1.
\]
外层格胞质量再乘 \(\varepsilon\)，所以一维误差的范数至多为
\(C_m\varepsilon^m\|f^{(m)}\|_1\)。可以直接对 g 使用单位格公式，避免另建 Fourier 仿射变换定理。

Mathlib 的一维导数变换公式要求全部至 m 阶导数可积。这是使用公式的资格；非零频率的上述定量上界只使用最高 m 阶范数。实际 Schwartz 切片满足前者。

实张量 E 可以先经过任意范数至多一的实连续线性泛函，再把实标量嵌入复数。该标量化与绝对收敛的和、Bochner 积分及导数交换；取实对偶上确界后保留相同 \(C_m\)，无需额外维数因子。若工程上选择固定坐标逐分量处理，则须明确另付该坐标的范数比较常数。

### 3.2 前置离散坐标至多各增加一次导数

对任何光滑向量函数 v 和格元 \([a,a+\varepsilon]\)，先用向量值微积分基本定理，再取范数：
\[
\varepsilon\|v(a)\|
\le \int_a^{a+\varepsilon}\|v(y)\|\,dy
+\varepsilon\int_a^{a+\varepsilon}\|v'(y)\|\,dy.
\]
这里没有对 \(\|v\|\) 求导。对所有格元求和，
\[
\varepsilon\sum_k\|v(s+\varepsilon k)\|
 \le \|v\|_1+\varepsilon\|v'\|_1.
\]

使用望远镜恒等式
\[
\prod_{i=1}^nQ_i-\prod_{i=1}^nI_i
=\sum_{j=1}^n Q_1\cdots Q_{j-1}(Q_j-I_j)I_{j+1}\cdots I_n.
\]
第 j 项先以绝对 Fubini 将后置积分移过第 j 轴的误差，再对 F 的原始一维切片使用 3.1。余下的正采样作用于 \(\|\partial_j^mF\|\) 的积分。逐前置坐标对光滑向量 \(\partial_S\partial_j^mF\) 本身使用格元估计，并对非负量使用 Tonelli，每个子集 S 恰出现一次、系数为 \(\varepsilon^{|S|}\)。无须反复证明参数积分是 Schwartz，也不对积分后的范数求导。

### 3.3 每个指定网格切片的合法性

仅有几乎处处定义的 \(L^1\) 类不能指定格点值。实际 F 是光滑剖面的指定代表。对于每个所用导数，Schwartz 衰减给某个
\[
\|\partial^\beta F(y)\|
 \le C_\beta\prod_i(1+|y_i|)^{-2}.
\]
例如先取 \(2n\) 次径向衰减便能得到这类乘积主界。它保证每组已固定网格坐标下的切片积分，以及计数测度和 Lebesgue 测度的全部换序均绝对收敛。不能把普通 Fubini 的“几乎处处切片可积”直接用于选定网格点。

这些逐函数衰减常数只保证合法性，最终误差常数仍是盒中明确列出的有限个混合 \(L^1\) 范数。因此可先对每个参数取得定性的 Schwartz 资格，再只对该有限表取得整个参数族的一致界。光滑紧支承零延拓是实际应用中足够的资格。这里不要求强度族的所有 Schwartz 半范数同时具有一致上界。

\(N=0\) 时 \(m=2\) 仍合法；\(n=0\) 单独处理，零维格点和与标准体积积分均为单点取值，误差恰为零。

## 4. 同样可复用的多维 Fourier 路线

上游已存在实际的多维 Schwartz 格点周期化及其所有导数和式。固定 Mathlib 已有任意有限坐标集的单位环面 Fourier 系数和绝对可和时的逐点重建。不能把名字为 Poisson 的现有一维定理误称为已完成的多维 Poisson 定理。

若走论文直接路线，令
\[
P(q)=\varepsilon^n\sum_{k\in\mathbb Z^n}F(\varepsilon(q+k)).
\]
还需证明其第 r 个环面系数为 \(\widehat F(r/\varepsilon)\)。环面积分接口使用 \((0,1]^n\)，标准整数格基本域接口使用 \([0,1)^n\)；须用有限个坐标边界零测度接合，或使用等价基本域，不能当作定义相等。

对 \(r\ne0\) 选 \(|r_i|=\|r\|_\infty\)，沿该轴分部积分 M 次，得到
\[
\|\widehat F(r/\varepsilon)\|
 \le (2\pi)^{-M}\varepsilon^M\|r\|_\infty^{-M}
      \max_i\|\partial_i^MF\|_1.
\]
第 q 个非零整数壳恰有 \((2q+1)^n-(2q-1)^n\) 点，且至多
\(2n3^{n-1}q^{n-1}\)。\(M=N+n+1\) 时余下标量和是
\(\sum_{q\ge1}q^{-N-2}\)，因而可绝对重建每个平移点。平移因子为
\(e^{+2\pi i r\cdot s/\varepsilon}\)，只取模一，不对它求导。

也可直接使用已有 Fourier 衰减定理，取输出导数阶零，付
\(C_{n,M}\sum_{a=0}^M\|D^aF\|_1\)，配合已有格点逆幂可求和定理。逐轴路线减少了新构造环面商和周期化系数的工程，但它使用指定的混合导数表；仅有纯坐标 M 阶数据时不能未经证明切换合同。论文的完整有限导数表覆盖两种路线。

## 5. 强度递推的有限阶预算

原文 3060–3071 的算子 \(\mathcal H_j\) 至多读取输入的 j 阶导数。设输出观察阶为 l，空间求积所需阶为 \(M=N+n+1\)。一个充分的入口选择是
\[
R_0=Q_0+\max(M,l+1),\qquad R_a=R_0-a.
\]
对每个 a，给 \(\ell^at_a,\ell^ae_a\) 预留 \(R_a\) 阶，便有
\[
R_a\ge M,\qquad R_a\ge l+Q_0-a+1,\qquad
R_a+j=R_{a-j}.
\]
最后一式准确支付 \(H_a=-\sum_{j=1}^a\mathcal H_jt_{a-j}\) 的递推。连续均值中 \(d^at_a\) 只需要展开到 \(Q_0-a\)。不应把整个多项式 t 的每一项都无差别展开到最高 \(Q_0\)，再误判输入阶数不足。

这些是强度及已组装算子表的有限阶数；实际 primary 和几何原始 jet 的附加阶数另由其生产者列明。所有这些有限数量在发送 \(h\downarrow0\) 以前取最大。

细宽的 \(T=-E_{40}/A_0\) 来自同一个旧样本。先选定细宽的 \(R_0\)，再要求旧 X,Y,Z 在足够高的固定阶给出 \(d_1\)-尺度价格。旧场的构造不依赖后选细宽强度；原文 [3163–3178、3239–3250](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3163-L3250) 的有限顺序可以容纳这一依赖。最终确定性界先对同一受控函数类中的所有 t 成立，再代入实际后选 t，不需要宣称它与旧样本独立。

## 6. 从全格公式连接到真实有限站点

[2801–2807](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2801-L2807) 指定每个输入图中的实际矩形格。其相容的具体有限选取如下，仍须原 #8 给出同一实际数据的 Lean 生产者。

先固定每窗的紧集 \(A_i\)，紧含于真实中心系数图的开域，并覆盖整个 \(\operatorname{tsupport}\zeta_i\)。对给定宽度及 h 定义
\[
S_{i,d,h}=\{k\in\mathbb Z^n:o_i+d h^\delta k\in A_i\}.
\]
有限性可直接由包住 \(A_i\) 的有界坐标盒构造：每个坐标用 ceil/floor 的整数闭区间，取有限笛卡尔积，再按中心属于 \(A_i\) 筛选。无需把“任意有限子集的计数上界”误用成这个覆盖结论。

[3049–3075](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3049-L3075) 给
\(t_{i,0}=C\zeta_i^2q_i+\chi_i^2R_iP_KT\)，且每个更高修正都有 \(\chi_i^2\)。因此同一族的每个 t 都支撑于 \(\operatorname{tsupport}\zeta_i\)。在内部修正之外仍可有 \(C\zeta_i^2q_i>0\)，故必须包含保护函数的肩部，不能只纳入 \(\chi_i\) 的支撑。

上述 S 在抽样前固定，两个宽度均如此，且与后来 t 的选择无关。所有遗漏站点的实际强度精确为零。将支撑紧含于图内的完整平滑乘积零延拓后，有限和与全格和相等，真实中心积分与全域积分也相等。固定站点观察导数不作用于 t，故所需各观察 jet 同样保留该中心支撑。

已有 finite_guarded_nativeGrid_metric_diagonal_jet_le 的 hsite 只有“已选标签落在所给中心域”这一方向。它没有返回 S，也没有证明所有非零站点已包含；这仍是本接线的实际输入。任意有限 S，尤其空 S，都满足绝对计数上界，因此计数本身不可能证明高阶有符号均值比较。

## 7. 若需要截尾，离散尾、连续尾和观察 cutoff 分别支付

另一种实际选取若只纳入部分可能非零站点，须先证明每个遗漏离散站点都满足
\(|Y|\ge c h^{-\nu}\)，其中 c>0 固定。若连续比较也改变了中心积分域，须另外证明连续差异域的同一远距包含；不能仅从遗漏离散点的位置推出该连续条件。若连续项保持全域积分，此处连续差异恰为零。不能从纯返回项的锚点截断、载频延拓的 padding，或任意有限 S 的计数倒推出任何一个所需包含。

取整数 \(K_*,L\in\mathbb N\)，\(K_*\ge n+1\)，并对同一所需 jet 有
\((1+|Y|)^{K_*+L}\|F(Y)\|\le B\)。在分别已证的离散／连续遗漏区域抽出
\(c^{-L}h^{\nu L}\)：

- 离散侧，对所有有限遗漏子集使用 nativeGrid_packet_sum_le，得到至多
  \(2\cdot5^n Bc^{-L}h^{\nu L}\)；用非负主界的有限和上界可传到整个遗漏格点和。
- 连续侧，把实际可测遗漏区域的 indicator 乘入同一个剖面，使用 normalized_center_integral_norm_le，付
  \(Bc^{-L}h^{\nu L}\int(1+|Y|)^{-K_*}dY\)。
- 固定外观察 cutoff 的缺陷使用 halfHermitianKernel_cutoff_defect_jet_le 及其中心积分版本；它们接收同一个实际 cutoff 平台、距离 R 和两个原始槽的剖面价格，给 \((d/R)^L\) 因子。这不生产“遗漏中心都远离 x”的条件。

选择 \(\nu L\ge N\delta\) 即可支付预定空间幂；真实核中截断的导数保留在核内。全支撑有限格选取和截尾选取是两种明确的接法，不能在证明途中无记录地切换。

## 8. 中心换图和全局重叠

Poisson 首先在产生该站点的原生中心图中使用。若 \(u=\psi(z)\)，连续中心密度需乘
\(|\det D\psi^{-1}(u)|\)，并把其真实中心导数计入表。格点也随 \(\psi\) 逐点映射；一般非线性换图不会把它变成新的等距矩形格。观察点处的张量运输是另一操作。已有绝对 Jacobian 换元公式适用，不需取向。

全局求和使用在观察点 x 可能贡献的真实扩大支撑数：包括强度外肩、波包支持范围及保留的观察外窗。上游已在固定准备数据 G 后、所有尺度之前给 enlarged-support 图的度数 D。在同一点相交的不同 atlas 指标至多 D+1 个。真实窗口贡献先按该 atlas 指标分组，并证明各贡献支撑包含于对应扩大集合；若每个 atlas 指标至多挂载 H 个窗口贡献，则逐点项数至多 H(D+1)，其中 H 由固定有限菜单、窗口类型及有限宽度种类支付。也可先在每组内求和并付该固定常数，再使用 D+1 的组数界。若多个贡献映入同一个 atlas 指标，单靠支撑包含不能省去这个重数。角向规则中的正权重仍按质量一使用，不为其额外支付节点总数。

项目 nativeGrid_partition_overlap 只计给定 partition 的 fintsupport，不能直接代替更大的 \(\zeta_i\) 或观察外窗的重叠界。若先去掉观察 cutoff，再逐窗累加一个无空间衰减的统一尾界，可能出现随细化尺度增长的窗口总数。应保留真实支撑作点态有限重叠，或由生产者提供另一个带空间衰减的全窗求和界。

## 9. 固定版本中的可复用接口

| 来源 | 已核的实际接口 | 用途与未自动支付的事项 |
|---|---|---|
| Mathlib / Analysis/Fourier/PoissonSummation.lean | SchwartzMap.tsum_eq_tsum_fourier；Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable | 都是一维实定义域、复标量目标；后者允许以连续、实线衰减及 Fourier 整数点可求和替代 Schwartz 打包。 |
| Mathlib / Analysis/Fourier/FourierTransformDeriv.lean | Real.fourier_iteratedDeriv；Real.pow_mul_norm_iteratedFDeriv_fourier_le | 一维精确乘子；多维有限阶频率衰减。需要实际导数可积资格。 |
| Mathlib / Analysis/Fourier/FourierTransform.lean | Real.norm_fourier_le_integral_norm | 非零频率分部积分后的范数估计。 |
| Mathlib / MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean | intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le | 完备向量目标的真实 FTC。先向量积分、再取范数。 |
| Mathlib / MeasureTheory/Integral/IntervalIntegral/DistLEIntegral.lean | norm_sub_le_integral_of_norm_deriv_le_of_le | 可直接复用的格元位移上界，亦覆盖非完备范数目标。 |
| Mathlib / MeasureTheory/Integral/Prod.lean | MeasureTheory.integral_prod、integral_prod_symm | 在已给混合测度绝对可积性后换序；不能生产指定网格上的 a.e. 例外排除。 |
| 上游 / Paper/SchwartzLatticeJetBounds.lean、SchwartzLatticePeriodization.lean | schwartz_lattice_jet_majorant；schwartz_lattice_periodization_regular | 已有多维格点周期化、光滑性、导数和式及周期性；不含本次所需 Fourier 系数辨认。 |
| Mathlib / Analysis/Fourier/AddCircleMulti.lean | UnitAddTorus.mFourierCoeff_eq_integral；hasSum_mFourier_series_apply_of_summable | 有限维环面系数及复标量逐点重建。 |
| Mathlib / Algebra/Module/ZLattice/Basic.lean、Summable.lean | ZSpan.isAddFundamentalDomain；ZLattice.summable_norm_pow_inv | 标准整数格基本域及指数大于格秩的逆幂和。 |
| Mathlib / MeasureTheory/Group/FundamentalDomain.lean | MeasureTheory.IsAddFundamentalDomain.integral_eq_tsum'' | 从环境积分展开平移基本单元，需要真实可积性。 |
| Mathlib / MeasureTheory/Measure/Haar/InnerProductSpace.lean、NormedSpace.lean | PiLp.volume_preserving_ofLp/toLp；MeasureTheory.Measure.integral_comp_smul_of_nonneg | EuclideanSpace 与乘积坐标的体积一致及正缩放 Jacobian。 |
| Mathlib / MeasureTheory/Function/Jacobian.lean | MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul；integral_target_eq_integral_abs_det_fderiv_smul | 同一真实换图的绝对 Jacobian；要求实际导数和单射／partial homeomorphism。 |
| 项目 B08 / NativeGridCounting.lean | nativeGrid_ball_card_le；nativeGrid_packet_shell_count；nativeGrid_packet_sum_le | 同一原生格、任意有限截取的计数和绝对和；不生产站点覆盖或抵消。 |
| 项目 B08 / GuardedSqrt.lean、FiniteGuardedSqrt.lean | guardedIntensity；guardedIntensity_eqOn_plateau；finiteInnerCorrection_plateau | 已有强度定义和有限修正的平台保留，可接全肩部支持论证；实际窗口与 t_a 仍须实例化。 |
| 项目 B08 / ContinuousCenterEnvelope.lean、HermitianKernelCutoff.lean、HermitianCenterIntegral.lean | normalized_center_integral_norm_le；halfHermitianKernel_cutoff_defect_jet_le；halfHermitianKernel_centerIntegral_cutoff_jet_le | 实际绝对中心积分及固定观察 cutoff 缺陷；中心可测与冻结价格不推出中心导数。 |
| 项目 / Convergence/Smoothing/NativeGridOverlap.lean | nativeGrid_partition_overlap；exists_finite_nativeGrid_partition | 真实 partition 的重叠和有限图族；外 guard 须另接真实包含。 |
| 上游 / Initialization/Geometry/UniformSupportDegree.lean、RawCutoffGeometry.lean、ScaledBufferedAtlas.lean | exists_uniform_enlargedSupport_degree；rawCutoff_support_subset；rawCutoff_multiplicity_of_degree；enlargedSupport_compact | 所有尺度前给扩大支撑度数、真实包含与紧性；仍须把论文贡献支撑接到该实际图族。 |

这些为源码合同核对，未在当前不可用执行环境中重新编译；源码自带的 #print axioms 命令不是本次已执行的输出。

## 10. 剩余实际依赖与检验边界

| 原节点中的具体依赖 | 本次已缩小的合同 | 仍须生产的对象 |
|---|---|---|
| Q02.01 → Q03.02 | 同一完整物理 Hermitian 核，在真实对角线上有 l+M 阶混合 Gaussian 表 | 实际 primary、重建、连接、截断及统一参数表的组装。 |
| Q02.02 → Q03.05 | 每个允许角节点元组的正质量一权重及 P 阶矩精确性 | 原 #8 的真实球律、strata、节点和选后权重；B03 已认领桥不重复实现。 |
| Q03.04 → Q03.05 | \(R_a=Q_0+\max(M,l+1)-a\) 的强度入口表 | 同一全局 H_a 递推、固定 guards、真实 t 和 e 及所有价格。 |
| 实际站点 → Q03.05 | 抽样前覆盖整段 \(\zeta_i\) 支撑的有限 native grid，或明确双尾替代 | 包含关系、同一两宽度标签集、平滑零延拓；不能只给任意 Finset。 |
| 空间比较 | 一维 Poisson + 向量格元估计 +有限坐标 Fubini，或已有多维周期化 + 系数接线 | 对实际剖面的 Lean 实例化与逐点可积性。 |
| 局部 → 全局 | 真实贡献支撑包含于尺度前固定度数的扩大图族，按 atlas 指标分组并支付固定窗口重数 H | 同一中心 chart、同一观察纤维运输、外窗支撑合同及每组重数界。 |
| Q04.02 → 后选细宽强度 | 先固定有限入口阶，再对全部合格旧样本给同一旧中性表 | 旧 X/Y/Z 的实际高阶确定性价格和同一后选 t 的成员资格。 |

以下例子检查前提必要性，不是论文反例：

1. 在 \(L^1\) 等价类中改变所有格点值不改变积分或弱导数；故任意平移公式必须指定连续实际代表。
2. \(e^{-Y^2}1_{\{Y\ge0\}}\) 的硬截断在零平移下出现一阶边界误差，不能代替本记录的平滑零延拓或有据可查的尾估计。
3. \(t(z)=1+\tfrac12\cos(2\pi z_1/(d\varepsilon))\) 在零平移格点上恒为 \(3/2\)，可以产生量级一的误差；它违反所需 \(\ell\)-尺度导数表。
4. \(K^\circ(z,Y)=(2+\cos(2\pi z/(d\varepsilon)))\psi(Y)^2\)，\(\psi\) 为非零实 Schwartz 函数，具有一致的冻结站点观察价格，却没有所需慢中心导数表。它也可写成半 Hermitian 平方。这个例子明确说明：B08 的固定站点核价格不能单独推出 Q03.05。

论文的 (H2) 是水平放置及其低阶价格，不能代替这里的慢中心高阶表。原文 2320–2349、2453–2473、2565–2573、2741–2804、2993–3004 和首次／后续入口选择给出所需表的来源；这些实际依赖保持在原所有者名下。本次仅补充明确的接线，不引入额外公理，不把遗漏的实际输入当成 Theorem 1 的新前提，也不把文档数学复核计为 Lean 验收。
