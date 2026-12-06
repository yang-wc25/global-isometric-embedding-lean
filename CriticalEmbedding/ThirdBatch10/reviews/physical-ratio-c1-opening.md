# 第 1954 行的谱比导数怎样穿过零开口

固定原稿 `60a95780c6dbbfca98a43b67b6837965cf17ff1d` 第 1928–1959、2382–2414 行。零开口的高余秩节点要附带左右各两个已选的核向量。同一个高节点可以附带随 t 变化的不同左二平面。以下延续是在这个有标记的参数空间上进行的。

## 局部引理

固定一个材料标记。在高节点 \(\xi_h\) 的有限维实角图上，实际矩阵铅笔光滑，余秩为 r，其关于固定互补主元的 Schur 映射 \(S\) 在 \(\xi_h\) 处为零且微分满射。给定第 1952 行的光滑左标架 \((a,c_0+t c_1)\)、固定右实二标架以及同一材料低数据。两套标架用高节点的核坐标表示。设 \(t_0\ne0\) 已取足够小，使中央受限相容方程在所选右根处简单，中央 Hermitian Gram 正定，且中央模型的谱比在 \(t_0\) 横截。则存在 \(\varepsilon_0,\delta,c>0\)，使对每个 \(0<\varepsilon<\varepsilon_0\)，沿相应真实普通节点角曲线，在 \(|t-t_0|\le\delta\) 上，同一根分支算出的谱比满足 \(|\partial_tR(\varepsilon,t)|\ge c\)。符号在这一盒中固定。

### 1. 不含开口倒数的左右核标架

写实际矩阵为 \(M(\xi)=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)\)，高节点处 \(A\) 是可逆的 \((n-r)\) 阶互补块，附近继续可逆。令 \(S=D-CA^{-1}B\)。在这个**固定高节点分解**里有两个恒等式

\[
 M\binom{-A^{-1}Bv}{v}=\binom{0}{Sv},\qquad
 (-u^TCA^{-1},u^T)M=(0,u^TS).
\]

在短 t 区间上，用预选二标架的光滑补空间构造秩 \(r-2\) 矩阵 \(K(t)\)，使其右核和左零行空间恰为选定二平面。给 Schur 图指定 \(Z(\varepsilon,t)=\varepsilon K(t)\)。满射微分给局部光滑截面，取 \(\xi(\varepsilon,t)=\psi(Z(\varepsilon,t))\)，其余自由角坐标固定。此时 \(S(\xi)=Z\)、\(\xi(0,t)=\xi_h\)。将选定左右二标架代入上面两式，得到联合光滑的四个向量。非零开口时它们张成实际两个核；零开口时它们仍线性独立、落在维数 r 的核内，并保留所选标记。证明用到 \(\ker(\varepsilon K)=\ker K\) 仅在 \(\varepsilon\ne0\) 的点态事实。无需将 \(\varepsilon K\) 求逆或对跨越秩跳的整个核投影求导。

### 2. 同一根的行数据与中央切片

对于任一提升的左应力 Q 和右向量 b，\(X=Qb\)，\(f_Q(k)=\langle e_b,(D_k\widehat B)Q\rangle\)。在固定材料低数据下，\(\widehat B\) 是满行秩的实际形状映射。由 \(\widehat B^t e_b=\xi\odot b\) 可写

\[
 e_b=(\widehat B\widehat B^t)^{-1}\widehat B(\xi\odot b).
\]

此式先对真实核读数使用 \(\xi\odot b\in\mathrm{im}\,\widehat B^t\)，再作复线性延拓。它只逆材料形状的固定 Gram，故对上述标架联合光滑。材料导数 \(D_k\widehat B\) 是读数中的输入，t 仍只改变标记角分支。左右帧若作光滑规范化，只需所选两列自身的正 Gram；它们在零开口仍独立。若改而求整个普通铅笔的伪逆，收缩的非零奇异值一般会带来 \(1/|\varepsilon|\)，并无此处需要的跨零光滑性。

在右复射影图取 \(b+z\bar b\)，相容式 \(C(\varepsilon,t,z)=0\) 对 z 是至多二次的全纯多项式，系数对 \((\varepsilon,t)\) 光滑。零开口中央切片上，\(C(0,t,0)=0\) 来自 \(A(a,c_0+t c_1)=B'(a,c_0+t c_1)=0\)，这里的 A 是原稿的交替型。实底层数据使 \(\bar b\) 也相容，故 \(z^2\) 系数为零。一次项正是第 1952 行的 \(-4\operatorname{Im}T_{12}(0,t)\)，在 \(t_0\) 附近不为零。因而该中央小段上有限 z 图中只有根 0；此事实强于只在某个中央点局部唯一。把复方程写成两个实方程，关于 z 的 Jacobian 行列式为 \(|C_z(0,t_0,0)|^2>0\)。隐函数定理给联合光滑分支 \(z(\varepsilon,t)\)，且 \(z(0,t)=0\) 在中央小段恒成立。实际行 \((X_i,f_i)\) 沿这个分支联合光滑。须在 \(t_0\ne0\) 上作此步，因为特殊的交叉中心 \(t=0\) 可以失去简单根。

### 3. 谱比的联合一阶正则性及其适用域

由这两行直接计算 \(T_{ij}=(f_j(\bar X_i)-\overline{f_i(\bar X_j)})/(2i)\)，得到联合光滑 Gram。中央正定给一个更小参数盒上的 \(\det T\ge d_0>0\)。令 \(u=2\operatorname{Im}T_{12}/\sqrt{\det T}\)，谱比有无特征向量选取的标量式

\[
 R(\varepsilon,t)=\left((u+\sqrt{u^2+4})/2\right)^2.
\]

非零开口时，该式由实际两列的 Gram 和两个带符号特征值的和积得到，恰等于 \(\lambda_+/|\lambda_-|\)。零开口时它给选定标架的中央读数。中央族的整个邻域身份将 \(\partial_tR(0,t_0)\) 确认为原稿穿零量导出的非零导数。由联合 \(C^1\)（实际为光滑），取 \(c=|\partial_tR(0,t_0)|/2\)，缩小盒即证引理。全程无需选取在秩跳处连续的全套特征向量，亦无需比较两种正 Hessian 补全的每个矩阵项。

虽然 \(\xi(0,t)\) 是同一个点，中央读数可以随左标记而变。\(\partial_t\xi(\varepsilon,t)=D\psi_{\varepsilon K(t)}[\varepsilon K'(t)]\) 甚至可以趋于零。这里并未得到在**无标记的** \(\xi_h\) 处延拓的单值谱函数，或独立于开口的角图逆 Jacobian 上界。先选一个足够小的固定正开口，再选其真实普通角图和紧内盒。其非零 t 导数由链式法则落实到一个真实角方向。

仅有共同 \(C^0\) 收敛不足以保存所选切片的统一地板。例如在以 \(t_0\) 为中心的小正值窗中令 \(R_0(t)=2+t-t_0\)，\(R_\varepsilon(t)=R_0(t)-\varepsilon\sin((t-t_0)/\varepsilon)\)。它一致收敛到 \(R_0\)，但 \(R'_\varepsilon(t_0)=0\)，导数的零点在每个固定内区间上的间距为 \(2\pi\varepsilon\)。端点值和均值定理至多能在每次开口后另找某处变分。本引理保留同一标记及一个固定小区间。

## 已有 Lean 签名及余下的实例

* P04 `exists_smooth_schur_family_lift` 对给定解析 S、已给的满射导数及全局光滑 \(Z:\mathbb R^2\to F\) 输出联合光滑的局部原像和 \(S(\psi)=Z\)。本地构造的 \(\varepsilon K(t)\) 可在内段外以 t 截断延拓，保持整条 \(Z(0,t)=0\)。该定理的结论不包括以上两条核标架恒等式或实际读数身份。P04 `physicalDerivative_of_kernel` 和 `existsUnique_physicalNormalLift` 是相应材料读数出口。
* B06 `exists_small_regular_transverse_parameter` 选 \(t_0\ne0\)。`exists_nearby_smooth_physical_compatibility_root` 接受逐列联合光滑、中心相容及非零虚交叉项。`exists_nearby_physical_root_spectrum` 再用中央正定 Gram，输出同一根的两支谱值及商。`continuedPhysicalRatio_baseSlice_germ` 另需中央行匹配和该复图的唯一根，得中央谱比胚及其导数等式。`exists_uniform_continued_physical_ratio_bracket` 提供完整闭窗的有符号地板；仅取小邻域的连续性结论也可使用 `eventually_partial_deriv_gt_half`。
* 要把现有结论用于这次实际取样，需把具体高节点的铅笔、左右提举标架和形状读数代入，证明 \(p=\varepsilon\) 下的联合行光滑性、中央切片匹配和相容根身份，再把固定正开口的角图接到实际抽样坐标。检阅的 P04/B06 声明提供这条链的中间出口。原 T8-BC.J1 认领保留几何与抽样图的实例接线；此次仅作数学与源码签名审查。
