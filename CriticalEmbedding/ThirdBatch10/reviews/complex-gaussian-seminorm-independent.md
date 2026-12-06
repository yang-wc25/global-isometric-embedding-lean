# 实际复二次高斯的导数递推独审

已核证明说明 3827 字节（SHA-256 `a924ef1e569740916dc733bbb920ab68ce25689695306075e82d01536d858e5e`）和复用说明 3426 字节（SHA-256 `ee14a99644f1eb0060e4186ea034ba8bc3b3ed4e0e3317c41ec0216e23be7839`）。当 \(\xi:E\to\mathbb R\) 为连续实线性泛函，\(H:E\times E\to\mathbb C\) 为对称连续实双线性映射，且给定 \(\sigma>0\) 满足 \(\operatorname{Im}H(x,x)\ge\sigma\|x\|^2\) 时，所写 Mathlib Schwartz 半范数界成立。

## 从实际相位计算

P04 的确切归一化是 \(q(x)=\xi(x)+H(x,x)/2\)，令 \(F(x)=\exp(iq(x))\)，\(r=\|x\|\)、\(G=\exp(-\sigma r^2/2)\)。\(\xi\) 为实值，故 \(|F|=\exp(-\operatorname{Im}H(x,x)/2)\le G\)。由双线性及对称性，

\[
 Dq(x)[v]=\xi(v)+\tfrac12(H(x,v)+H(v,x))=\xi(v)+H(x,v).
\]

P04 的 `quadraticPhase_contDiff`、`quadraticPhase_hasFDerivAt` 及复指数链式法则给 \(F\) 实光滑、\(DF=F\,L\)，其中 \(L(x)[v]=i(\xi(v)+H(x,v))\)。因此 \(\|L(x)\|\le A=\|\xi\|+\|H\|r\)，\(DL(x)[v](w)=iH(v,w)\)，\(\|DL\|\le\|H\|\)，\(D^jL=0\ (j\ge2)\)。这里 \(\|H\|\) 是 P04 的嵌套连续线性映射范数。坐标矩阵的逐项最大绝对值若要代入，需先支付相应的维数或换基系数。

设 \(J_k=\|D^kF(x)\|\) 为整个连续 k 重线性映射的算子范数。\(J_0=|F(x)|\) 由 `norm_iteratedFDeriv_zero` 得到。`norm_iteratedFDeriv_fderiv` 给 \(\|D^k(DF)\|=J_{k+1}\)，因为右侧柯里化是线性等距同构。对标量乘连续线性映射的逐点乘积使用 `norm_iteratedFDeriv_smul_le`，没有附加坐标因子；双线性标量作用 \((\lambda,U)\mapsto\lambda U\) 的算子范数至多为一。分配 k 个方向时，只剩全部落在 F 上的一项，以及恰有一个落在 L 上的 k 项。排列保持各输入范数的乘积。这给

\[
 J_1\le A G,\qquad J_{k+1}\le A J_k+k\|H\|J_{k-1}\quad(k\ge1).
\]

所有输入的高阶光滑性由实际函数构成；以上没有假设待证的衰减或高阶 jet 界。令 \(B=1+\|\xi\|+\|H\|\)。从零、一阶出发，归纳式右边第一项至多 \(k!B^{k+1}(1+r)^{k+1}G\)；第二项用 \(k(k-1)!=k!\)、\(\|H\|\le B\)、\(B,1+r\ge1\) 也有同一上界。由 \(2k!\le(k+1)!\) 得 \(J_k\le k!B^k(1+r)^kG\)。

## 权重、阶数与模型空间

取任意自然数权 m 和阶 k。\(0\le r\le1\) 时 \(r^m(1+r)^kG\le2^k\)。当 \(r\ge1\)，置 \(N=m+k\)，有 \(r^m(1+r)^k\le2^k r^N\le2^k r^{2N}\)。把 \(u=\sigma r^2/2\) 代入 \(u^N e^{-u}\le N!\)，即得对所有 x 的显式常数

\[
 C_{m,k}=k! B^k 2^k\max\{1,(m+k)!(2/\sigma)^{m+k}\}.
\]

\(m=0\)、\(k=0\) 均允许，尤其 \(C_{0,0}=1\)。这满足 `SchwartzMap.decay'` 用的 \(r^mJ_k\) 定义；先用实际光滑性与这些界构造 Schwartz 函数，再经 `SchwartzMap.seminorm_le_bound` 得其半范数界。第 2631 行的论文权是 \((1+r)^j\)，同时取 \(|\alpha|\le j\) 的坐标偏导。在实正交坐标中，每次沿单位坐标向量取值受上述算子范数控制，所以论文的 \(p_j(F)\) 可取 \(\max_{k\le j}\sum_{m=0}^j\binom jm C_{m,k}\) 作上界。

这个含定量 \(\sigma\) 的实 Fréchet 论证允许无限维赋范空间，亦不需 E 完备。有限维非零 E 可从严格正定和单位球紧性取得 \(\sigma\)。零维 E 上可任取 \(\sigma>0\)，仅有一点、\(F(0)=1\)，所有正阶 jet 为零。只有严格逐向正性而没有统一 coercivity 时，无限维断言不能照搬。例如实 \(\ell^2\) 上 \(H(x,y)=i\sum_{j\ge1} x_jy_j/j\)，在每个非零向量上虚部严格正，但 \(x=\sqrt j\,e_j\) 给恒定的 \(|F(x)|=e^{-1/2}\)，一阶权已无界（取 \(\xi=0\)）。

## 有符号谐波和复用范围

用 \(\ell\) 表示谐波编号，以免与权 m 混淆。对 \(\ell>0\) 取 \((\ell\xi,\ell H,\ell\sigma)\)。其负标签的实际波包是正标签波包的复共轭，等于 \(\exp(i[-\ell\bar q])\)，实线性项为 \(-\ell\xi\)，二次项为 \(-\ell\bar H\)，虚部地板仍为 \(\ell\sigma\)。共轭是实线性等距，所有半范数相同。在同一正虚部 H 上直接采用负指数倍数通常会指数增长。若考虑零谐波，指数等于 1，在非零实赋范空间上不满足正权衰减；这与允许半范数权 m=0 是两回事。

原 #8 的 T8-D `exists_schwartz_gaussian` 的实际结论是实内积空间上 \(e^{-\|x\|^2/2}\) 的实 Schwartz 见证。有限维正定矩阵的连续线性等价拉回和温和增长的二次 chirp 乘子可给固定 H 的定性复见证。上述递推额外给定量常数；并未给随抽样参数变化的高阶估计、白化时的测度 Jacobian 或真实两行逆。此次只作审查，无新 Lean 实现、认领或原生运行。
