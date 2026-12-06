# 第一张浸入片的实际参数芽与 B10 T27

本文核对项目 `yang-wc25/global-isometric-embedding-lean@b24411a2d7df25a59651e8101e9d8d1e01daed11` 的 B01 review-06，以及 Issue #1 评论 7456453136 登记的 B10 T27。T27 的拟议结论只支付一个模型映射的导数满射。它与原柱体构造相容，接入 T25 还要支付同一实际参数族的导数和联合光滑性。此次为源码和数学审查，0 Lean 命令、0 新声明、0 新认领。T25、T27 按所核记录均未完成原生验收。

## 从同一个参数芽取导数

固定带标记的第一张局部片 $i$、第二张材料图 $j$、自由时间内一点 $(a_0,q_0)$。材料模型为 $Q=\mathbb R\times E_n$，$q=(t,z)$；$Y$ 是环境空间，$N_i$ 是第一张片的固定法空间。写 $F=\widehat F_j$、$H(a,q)=\rho_i(F(a,q))$。从联合开集 $S_{ij}=(A\times(J\times Z_j))\cap F^{-1}(W_i)$ 取包含 $(a_0,q_0)$ 的乘积邻域 $A_0\times Q_0\subset S_{ij}$。对每个 $a'\in A_0$，等式 $H(a',q')=\rho_i(F(a',q'))$ 对整个 $Q_0$ 成立。在同一 $q_0$ 对材料变量求导，才得到参数芽恒等式

$$
J_H(a')=\Phi_i(J_F(a'))\quad(a'\in A_0),\qquad J_F(a')=(F(a',q_0),D_qF(a',q_0)),\qquad \Phi_i(y,D)=(\rho_i(y),D\rho_{i,y}\circ D).
$$

这里 $J_H(a')=(H(a',q_0),D_qH(a',q_0))$。只核对 $a_0$ 处两个一阶数据相等，不足以对参数求导。全式仅用真实图域上的取值。

## T27 与 Hessian 的两个输入槽

令 $y=F(a_0,q_0)$、$D=D_qF(a_0,q_0)$、$A_y=D\rho_{i,y}$、$B_y=D(D\rho_i)_y$。T27 的三空间依次取 $Q,Y,N_i$。review-06 第 42–76 行在开柱 $W_i$ 上给出 $\rho_i(y)=q_N(y-m)-g(p(y-m))$。因此 $A_y=q_N-Dg_{p(y-m)}\circ p$，以固定子空间包含 $R=\iota_{N_i}$ 为连续线性右逆，$A_yR=1$。$W_i$ 开且 $\rho_i$ 在其上光滑，故交付的是环境点 $y$ 的 `ContDiffAt ℝ 2 ρ_i y`。这里无须 $\rho_i(y)=0$ 或全域光滑。

T27 给出 $D\Phi_i|_{(y,D)}$ 满射。本应用仍须分别知道 $\Phi_i$ 在 $(y,D)$ 可微、$J_F$ 在 $a_0$ 可微，并证明 $D_aJ_F$ 满射。前两项分别来自 $\rho_i$ 的 $C^2$ 与连续线性算子复合，以及实际 $F$ 的联合光滑。若 $D_aJ_F(h)=(u,L)$，参数芽的链式法则给出

$$
D_aJ_H(h)=\big(A_yu,\ A_y\circ L+B_y[u]\circ D\big).
$$

两个 Hessian 槽须分清。若 $A_yR=1$ 在邻域内对同一 $R$ 恒成立，沿任意 $u$ 求导得 $B_y[u]\circ R=0$，即第二个输入槽限于法空间。单点的右逆恒等式连这一导数等式也不蕴含。柱体专用计算另有 $B_y[Rv]=0$ 作为**整个** $Y\to_L N_i$ 算子的等式，即第一个输入槽为法向量。其直接证明是 $pR=0$，故沿 $y+sRv$ 整个 $A_y=q_N-Dg_{p(y-m)}\circ p$ 保持不变。一般方向上的 $B_y[u]\circ D$ 仍须保留。

## 全环境参数满射须由实际双槽支付

review-06 第 82–101 行先选一个全局有限参数空间，标量名字为 `Fin 2 × Fin (2*n)`。两槽各有环境 $Y$ 的全部基坐标。两者使用同一固定标量图册和系数编码。第 96–101 行构造的 $N_i$ 值场，是将该片固定法空间的基向量逐分量装入这套环境系数所得到的方向；它们没有替换或缩小整族。已有 Lean 源码给出命名标量分量的每点同时一阶实现、对系数线的精确恒等式以及联合光滑。把它们装配成本文同一实际时空族的全环境导数满射，仍是待实现的物理接线。

具体地，给定任意 $u\in Y$、$L:Q\to_L Y$，设 $l_t=L(1,0)$、$l_z(w)=L(0,w)$。在当前时刻 $\eta(t)>0$，选同一系数方向 $h$，使两槽在材料点 $y_m=\gamma_j^{-1}(z)$ 的坐标数据为

$$
 V_h(y_m)=l_t/\eta-\eta' u/\eta^2,\qquad U_h(y_m)=u/\eta-tV_h(y_m),\qquad D_zV_h=0,\qquad D_zU_h=l_z/\eta.
$$

实现 $D_zU_h$ 时，要把 $(l_z/\eta)\circ D\gamma_j|_{y_m}$ 经实际切空间坐标识别交给标量图册；与逆图微分复合才恢复所要求的 $z$ 导数。逐环境基坐标同时实现这些 jet。真实系数线的场差为 $s\eta(U_h+tV_h)$：时间导数含 $\eta'(U_h+tV_h)+\eta V_h$，空间导数含 $\eta(D_zU_h+tD_zV_h)$，故同一 $h$ 给出 $D_aJ_F(h)=(u,L)$。方向可随标记点及目标 jet 改变，原参数空间保持同一个。这里只用指定点的 $\eta(t)>0$。

## 联合光滑、选参及所有权

上述参数芽与两个满射因子合成后，可向 T25 交付坏零点所需的实际 $D_aJ_H$ 满射。原 review-06 第 132–141 行沿全局法向参数方向使用柱体的精确有限差分，也能直接支付同一项；T27 是条件性的另一条接法。T25 另要求 $(H,D_qH)$ 在整个 $S_{ij}$ 上 `ContDiffOn ℝ ∞`。T27 的单点二阶正则不足以给出此项；须用 $F,H$ 的联合光滑与材料切片导数定理，按 review-06 第 125–130 行装配。随后才在同一参数空间对有限或可数图对取 AE 交，于指定正测度开集选择同一 $a$。原 Reference 保留带标记逆图与 $\ker D\rho=\mathrm{range}\,Di$ 的实际识别、初端同一推离量的空间横截、末端平移无交、L21 的紧零曲线及边界计数。B10 保留 T25/T27 的规范实现与验收。

## 固定来源

以下项目文件均按首段基线全文核对。

| 路径或登记 | Git blob、位置 |
| --- | --- |
| `CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-sheet-reduction-review-06/HANDOFF.md` | `fef27f2c881d9657bfe34a0c05e0b2d0c22f9fe3`，42–78、82–114、118–157、159–168 |
| `CriticalEmbedding/Incidence/FiniteJetFamily.lean` | `26d06b2cf3aaa345fbd719789c4d2b86b0a7497d`，39–59、113、181、192，命名系数、真实一阶读数和参数线 |
| `CriticalEmbedding/Coefficients/Continuation/GlobalJetAtlasParameter.lean` | `85284379fe7e11be4367371bbf07f0143c868634`，59、104、116，共同图册及每点参数微分 |
| `CriticalEmbedding/Coefficients/Continuation/AffineGlobalJetFamily.lean` | `d7084685f34e275f2b420ab9b7d16e5aad1feedc`，21、51、68，联合光滑与实际坐标 jet |
| `CriticalEmbedding/NewBatch10/first-jet-regular-zeros-plan.md` | `4cf4b66d05a137e701c4cf83bab165f2b85036b9`，16–31，联合光滑、坏零点及 AE 量词 |
| Issue #1 评论 7456453136，T27 声明头 | `bcb7d3ff91eda9e232fdd75d084e03d4d6de25b5`，534 字节，无末 LF，阶段一合同 |
| `CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md` | `81ec75f9223a9a8e0a2ba98bc1b976f856e1cd5f`，52–54，L19–L21 |
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，`Mathlib/Analysis/Calculus/ContDiff/Comp.lean` 和 `Mathlib/Analysis/Calculus/FDeriv/Comp.lean` | `e6c0c59e63096669d9f85c48ec8e52c43624d987`，709–728，参数切片导数；`c9148360ef7e4d811b131e05f6f34e299f4333da`，105 起，复合导数 |
