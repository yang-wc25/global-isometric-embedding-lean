# 原 Reference L22–L29：同一稳定法丛的显式球面泡、真实双零点消去与既有消费者

## 0. 状态、所属与精确对象

本文件是新增 B01 原有 StressChartTransport/Logs 范围内的数学与复用交接，继续原 #2 Reference 的既有 L22–L29。它不新增认领、公开 Lean 名称或规范源码，不改原合同；全部新增推导均未经过本轮 Lean 执行。原三直属分工保持，root 独占发布。AH38 是本窗最后实际验收的证明发布；AH39 四候选仍冻结未编。主定理仍 OPEN，未发现经独立验证的致命反例。本文也不复用已撤回的“B01 累计29”数字。

固定论文此段从 n≥3 开始。给定其已选光滑浸入 i:M→E_(2n)，记实际零延拓为 i⁺=graphLeft(2n,1)∘i:M→E_(2n+1)，以 N 表示最后常单位法向。论文另外选取的高度嵌入 b_h:M→E_(2n+1) 不参与本次法丛构造；不能因维数相同就识别两者的 normalSpace。M 允许不连通、不可定向及为空；每个局部几何步骤在指定非空分支内进行。模型为全 E_n，源流形 Hausdorff、紧、无边界。文中的 E_d 是欧氏内积模型，不将普通乘积最大值范数冒充欧氏内积；已发 graphCoordinates 是 WithLp 2 直和到 E_(2n+1) 的线性等距等价；普通乘积上的 graphConcat 则是连续线性等价，实际正交内积和平方范数展开由 graphConcat_inner、graphConcat_norm_sq 支付。

实际目标是为同一个 i⁺ 构造两个环境值光滑场 N',S':M→E_(2n+1)，逐点属于 normalSpace i⁺，且范数均为1、内积为0。原 L14–L21 的真实横截截面、相对指数不变性和逐分支偶性仍是上游生产义务；上一包给出其完整装配图，并未把数学推导当作已编定理。本包给出消费这些实际输入的局部构造，随后直接接已编 B02。原 L23 的拓扑度标号、L26 的边界度加法、L27 的一般零度球映射分类分别保留：本次显式构造支付此处需要的实际两零点消去，不声称已经证明那几个更一般的公开合同。原 owner 可据此为主证明选择无需该一般分类的实际构造路线，公开目标签名和任何必要前提不变。

来源：[论文127–174行](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L127)；[原L22–L29合同](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md#L55)；[上一包L14–L21](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md)；[实际graphCoordinates等距与graphConcat坐标公式](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Reference/GraphSeed.lean#L23)。

## 1. 公共局部数据先由同一个投影产生

### 1.1 真实秩 n 交空间

写 K_x=normalSpace i⁺ x，P_x=K_x.starProjection。已发 smooth_immersion_normal_projection 对同一 i⁺ 给出 P 的环境连续线性算子值光滑性；i⁺ 的光滑和导数单射性直接从同一个 i 经线性等距后复合得到。K_x 在实际 graph 等距识别下是 ν_i(x)⊕ℝN，故秩 n+1。输入 N'(x)∈K_x 且 ‖N'(x)‖=1 后，定义

\[
E'_x=K_x\cap(\mathbb RN'(x))^\perp,\qquad
Q_xv=P_xv-\langle N'(x),v\rangle N'(x).
\]

因 P 自伴、P N'=N'，Q_xv 属于 E'_x，且
v−Q_xv=(v−P_xv)+⟨N',v⟩N' 属于 (E'_x)⊥。正交投影的唯一性给 Q_x=(E'_x).starProjection；不是只在某一选定向量上相等。P 光滑及 N' 的二次秩一项给 Q 光滑。将子空间内正交维数公式作用于 ℝN'≤K_x，得到 1+dim E'_x=n+1，即 dim E'_x=n。单独的环境 N'⊥ 秩是 2n，不能取它替代 E'。

可复用：[同一浸入的法投影](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SmoothImmersionNormalProjection.lean#L16)；[B10单位方向投影及光滑性](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch10/TransverseComplement.lean#L26)；[投影唯一性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean#L180)；[子空间内的维数式](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/InnerProductSpace/Projection/FiniteDimensional.lean#L102)；[稳定法空间的实际range](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch10/StabilizedNormalColumns.lean#L66)。B10 的 unitNormalProjection_range_comp 另有“原range与该直线张成整个环境”的前提，本处不满足，也不调用它。

### 1.2 一次锚定的两向光滑坐标

只在 x₀ 选 E'_(x₀) 的一组正交归一基，令 B₀:E_n→E_(2n+1) 是其列等距嵌入。定义

\[
R_x=Q_xB_0,\quad G_x=R_x^*R_x=B_0^*Q_xB_0,\quad
c_x=G_x^{-1}R_x^*=G_x^{-1}B_0^*Q_x.
\]

G_(x₀)=I。由可逆集合开性，缩到同一真实开邻域 U，使 G_x 可逆；固定有限维空间上的求逆光滑，故 R,c 都是实际环境算子值光滑函数。c_xR_x=I 给 R_x 单射，range R_x⊆E'_x 且两者维数 n 给 range R_x=E'_x。因此在整个环境空间上 R_xc_x=Q_x：对真实 E'_x 向量是恒等，对其正交补因 c=cQ 而为零。对 v∈E'_x，可以简写逆坐标为 G_x⁻¹B₀* v；若写全环境算子则不可省最右 Q_x。若中心仅选代数基，G_(x₀) 只是正定可逆，不能写成 I。

这给局部坐标与逆重构两个方向，无需先安装整套全局 E' 向量丛实例。可复用：[可逆算子开邻域](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean#L563)；[固定空间求逆光滑](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L851)；[已有近投影双射入口，可选](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Reference/NearbyPlanePolar.lean#L48)。

### 1.3 旧 ν_i 的等距标架

泡映射需要旧 ν_i 的光滑等距标架。先按1.2对旧 ν_i 的投影取得同一批线性独立列 r_j(x)，再以其实际 Gram 矩阵的正根逆作归一化：

\[
G(x)_{ij}=\langle r_i(x),r_j(x)\rangle,\qquad
e_i(x)=\sum_j\big(\sqrt{G(x)}^{-1}\big)_{ji}r_j(x).
\]

positive_root_orthonormalization 已证明这些字面列正交归一、张成相同空间及反向重构；smooth_positive_matrix_root 对 selfAdjoint 矩阵子空间中的正定点，证明同一个 CFC.sqrt 及其矩阵逆光滑。为支付“Gram取值于子空间”的真实光滑性，可用固定实线性映射 A↦(A+Aᵀ)/2 到 selfAdjoint.submodule，有限维使其连续；它作用于对称 Gram 恰等 Gram。随后实际链式法则与有限和给 e_i 光滑。这里没有由逐点任选 basis 推出光滑的步骤。有限 Gram–Schmidt 也可替代，但不新建重复消费者。

可复用：[实际正根归一化](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/PositiveRootOrthonormalization.lean#L22)；[同一个正根和逆的光滑性](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/SmoothPositiveMatrixRoot.lean#L28)。已有 B10 SmoothTwoFrame 是两列消费者，不把它冒充 n 列的一行定理。若未来另需全局核丛，Phase1 的实际 normal row、BundleKernel atlas 和 KernelLift 可再接入；本包的主路线仅用上述实际局部算子。

## 2. L22–L25：可直接计数的光滑泡

### 2.1 在原零点之外变成固定单位坐标

设 s 是原实际 ν_i 截面，零点有限且简单。在需要修改的分支选避开这些零点的坐标框球。取其中心值的单位方向 a₀，并缩球使整个球内 ⟨s(x),a₀⟩>0；这里 s 表示同一个等距法框内的坐标。选0≤η≤1的光滑截断，在较小闭球的邻域为1、支撑紧含外球，令 s_flat=(1−η)s+ηa₀。整个变形仍在这个严格正半空间，故不新增零点；在外侧开领圈原值不变，在较小球恒为同一个单位坐标 a₀。无需假设旧 s 已单位化。在泡所在区域进一步选坐标基使 a₀=e₁；与原材料切基的相对方向号在整个连通框球中是一个常数 γ∈{±1}。

固定 n≥3，因此避有限点后的分支中有这样的非空小球。只对原指数和非零的分支放泡；这些分支各含至少一个旧零点，所以其数由原有限零集控制。无需在这里另行证明所有连通分支有限，也没有在零点集合旁选球的冲突。

### 2.2 单泡的字面公式

取0<c<r₀<R<1，s=‖u‖²，并用固定 Mathlib smoothTransition 定义

\[
\beta(s)=c\left(1-\mathrm{smoothTransition}
  \left(\frac{s-r_0^2}{R^2-r_0^2}\right)\right),\qquad
B(u)=\frac{(2\beta(s)u,\ s-\beta(s)^2)}{s+\beta(s)^2}.
\]

β 光滑、非增；s≤r₀² 时 β=c，s<R² 时 β>0，s≥R² 时 β=0。分母在 u=0 时为 c²，在 u≠0 时至少为 ‖u‖²>0，因此全域光滑。直接平方恒等式给 ‖B(u)‖=1，且 ‖u‖≥R 时 B=N=(0,1)。故可在每个正尺度、平移后的小球上放此泡，球外逐点取 N；R<1 保证每个球边界有真正的恒等开领圈。

取任意正交 Q 并预合 B∘Q。方程 B(Qu)=τa，τ=±1、a=(a₀,0)，其末坐标为0先给 ‖Qu‖=β≤c<r₀，故 β=c；再由前 n 坐标得到 Qu=τca₀。这就是全部两个根。由于根周围 β 恒为 c，

\[
DB_{\tau ca_0}(h_\perp+h_\parallel a_0)
       =c^{-1}(h_\perp,\tau h_\parallel).
\]

它是到 T_(τa)S^n 的线性同构；两指定值在固定纤维坐标球上均正则。其外法向在先的符号均为

\[
\delta=\operatorname{sgn}\det[B,DB\cdot Q]
       =(-1)^{n-1}\det Q .
\]

这里包含球坐标的正尺度因子，故符号不变。固定 Mathlib 的 stereoInvFun 在 β>0 区对应输入 2u/β，不能误写为 u/β；本实际计数无需调用一般球面度理论。全环境物理 N' 的值在较大球 S^(2n) 上，本文的“±a正则”仅指刚才固定纤维球 S^n 的这两个值，不声称物理 N':M→S^(2n) 对它们是满秩映射。

可复用：[smoothTransition取值和光滑性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L147)；[逆立体投影的实际尺度](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L118)；[范数为一时的光滑球值限制](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/Instances/Sphere.lean#L443)。

### 2.3 同一物理截面的导数与两个实际指数

把旧等距法框与最后 N 合为 F_x:E_(n+1)→K_x。令 w=(s_flat,0) 是同一实际稳定法场，在泡内 w(x)=F_xa。泡给物理 N'(x)=F_xB(Qu)，球外 N'=N。全局只用一个公式

\[
\widetilde s'(x)=w(x)-\langle w(x),N'(x)\rangle N'(x)\in E'_x .
\]

它在所有外领圈严格等于 w，故光滑拼合；外侧旧零点邻域 s_flat=s。在泡内写 V(y)=a−⟨a,y⟩y，于是 s'=F_xV(B(Qu))。零点处 V=0，移动标架项 (DF_x)V 消失，实际导数是 −τF_xDB·Q，再乘正的球坐标尺度。不能写成 −τD(N')：后者另含 (DF_x)B，通常不为零。这里恰是同一真实截面、同一框、同一个参数点上的导数。

新简单零处以材料切基 t=(t₁,…,t_n) 定义

\[
\operatorname{ind}'_x
 =\operatorname{sgn}\det[Di^+_xt,\ D\widetilde s'_xt,\ N'(x)].
\]

换切基 t↦tC 只乘 (det C)²。对 N'=N 的旧零，这个方阵是 [Di_xt,D\widetilde s_xt] 与1的分块对角和，所以指数逐点与旧指数相同。为计算泡的数值符号，以下固定 t_j=(Du_x)⁻¹e_j 为同一材料放泡坐标 u 诱导的连续有序切框；各小球坐标只再作平移和正尺度，不改变方向。令 γ=sgn det_(E_(2n+1))[Di⁺_xt,F_xe₁,…,F_xe_n,N]，等价于旧水平 E_(2n) 中材料框与前 n 法框列的方阵方向号。这个非零连续行列式在连通框球内符号恒定，δ也按同一个材料坐标方向计算。若在γ中改用任意另选切基 t，导数项的符号须写为 δ·sgn det(Du_xt)，不能只改γ而仍把导数符号写成原坐标中的δ。将球面“外法向在先”改成稳定式中 N' 在最后，给同一个 χ=γ(−1)^n，于是

\[
\operatorname{ind}_{\tau a}'=\chi(-\tau)^n\delta
       =\gamma\tau^n\delta,\qquad
\operatorname{ind}_{+a}'=\gamma\delta,\quad
\operatorname{ind}_{-a}'=\gamma(-1)^n\delta .
\]

两根不能各自独立选择方向号。全空间不可定向不妨碍这个局部公共 γ，也不妨碍基变平方给出的全局相对指标。

### 2.4 偶数指数直接消去与原度数合同边界

偶维且原分支指数和 e≠0 时，取 m=|e|/2 个互不相交的小球，每泡选 δ=−γ sign(e)。可以在同一个 s_flat 恒为 a 的球内放下任意给定有限个小球；每个外领圈取同一个 N。各泡新增指数和为 2γδ，故新总和 e+2γmδ=0。若兼容标架 γ=1，偶维时 e>0 用 Q=I，e<0 用一次反射。e=0 不插泡；奇维保留 N'=N，使用原 L18 的逐分支 e=0。新增零均简单，旧零及其指数保持。

若另给整数 k，可放 |k| 个泡并取每泡 δ=sign(k)，k=0 取常 N。这已显式确定两指定值的全部局部符号和真实零点数；将其识别为某一形式化拓扑度定义下的“塌缩边界映射 degree=k”仍是原 L23 的独立义务，不能从文件名或预期性质当作已证明。实际 L25 的选择只需刚才有限零点计算。此替代证明不增加原论文主定理前提，也不改公开合同。

## 3. L26：为这两个旧零点构造真正坐标盘

### 3.1 逐点删除有限禁点保持连通

在固定连通分支 C 中取一对相反简单零 p₋,p₊，令 F 为其他全部零点。C 因流形局部连通而开。若 U 是删前若干点后仍开且预连通的集合，p∈U，选含 p 的坐标开球 B⊂U。n≥2 时 B\{p} 非空连通：固定库的全模型去原点连通性，经 univBall 的实际全模型到开球同胚，再经原流形图运输即可。

如果 U\{p}=A⊔C₁ 是非平凡相对开分离，U\{p} 开使两侧在 U 中开。B\{p} 连通故落在一侧，设落在 A。于是 A∪B 与 C₁ 分离 U，矛盾。对有限禁点归纳得到 Ω=C\(F∪{p₊}) 连通且开。后面选取的 p₋ 和 y 都在 Ω，保证非空；无需使用一般道路分类、可定向性或整个 nice_atlas' 包。

可复用：[开连通分支](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Connected/LocallyConnected.lean#L76)；[模型去一点连通](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Connected.lean#L121)；[univBall实际源、目标和中心](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean#L125)；[开分离判据](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Connected/Clopen.lean#L248)。此逐点删除专化仍需 Lean 装配；本文没有声称库中已有同名全流形定理。

### 3.2 紧支撑小平移的同一个光滑逆

在 Ω 中选同时容纳底坐标和1.2真实 E' 框的球。模型上取光滑 χ，0≤χ≤1、χ在当前点的邻域等于1、闭支撑 K₀ 紧含球内。已有 ContDiff.lipschitzWith_of_hasCompactSupport 给全空间 Lipschitz 常数 L。对足够小 d 使 L‖d‖<1，令

\[
\phi_d(u)=u+\chi(u)d .
\]

φ_d−id 的全空间 Lipschitz 常数小于1。LipschitzOnWith.approximatesLinearOn 与 ApproximatesLinearOn.toHomeomorph 以 f'=id 直接给正向函数恰为此 φ_d 的全空间同胚；源 E_n 有限维实空间，完备，n≥3 因而非平凡，‖id‖=1。无需另外实现 Banach 不动点。

写 ℓ=Dχ_u，Lipschitz 导数界给 ‖ℓ‖≤L，于是 1+ℓ(d)>0。实际 Dφ_u(h)=h+ℓ(h)d，正是 LinearEquiv.dilatransvection；有限维提升为连续线性等价后，用 Homeomorph.contDiff_symm 得同一个全空间逆光滑。球外 φ=id，双射性推出 φ(球)=球。χ 的闭支撑紧含球，故两向在边缘开带均恒等；经原图拼回 M，得到固定禁点邻域的实际光滑自同胚。所有小步都只发生于 Ω，有限次的支撑并仍避开 F∪{p₊}。

可复用：[ContDiffBump](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/BumpFunction/Basic.lean#L137)；[紧支撑光滑函数全局Lipschitz](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/RCLike.lean#L155)；[全空间同胚](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ApproximatesLinearOn.lean#L428)；[Lipschitz导数界](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Basic.lean#L946)；[真实秩一线性等价](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Transvection/Basic.lean#L313)；[有限维连续化](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Module/FiniteDimension.lean#L368)；[同一逆的光滑性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Operations.lean#L947)。

### 3.3 只用实际环境算子提升和有限开轨道

使用同一步的局部 R,c,Q，在框域 U 中定义环境算子

\[
L_x=R_{\phi x}c_x+I-Q_x,
\]

U 外定义 I。对 U 内 φx=x 的点，因 R_xc_x=Q_x，L_x=I 作为整个环境算子严格成立；所以沿固定底紧集 K 的开补粘合，得到环境 CLM 值光滑函数。K 取包含移动集闭包的紧集，紧含 U；在流形上不写无意义的“φ−id”。对真实 v∈E'_x，L_xv=R_(φx)c_xv∈E'_(φx)。逆向以 φ⁻¹ 和同一局部框给 L⁻，有 L⁻_(φx)L_xv=v 及反向恒等，仅在真实纤维上断言。无需也不声称 L_x 在整个环境空间上可逆。

以这些底自同胚及其纤维提升和逆所成的有限字，定义 Ω 中的可达等价关系。每个轨道开：在轨道中任一点取上述局部球，所有足够小 d 将该点送至一整个坐标邻域。所有等价类均开，Ω 连通，所以只有一个轨道。故 p₋ 可经一个有限复合 Φ 送至任意预选 y∈Ω。此处“有限”来自生成关系的有限字定义，无需从无限迭代中抽收敛极限，也无需先生产光滑嵌入弧。

记复合纤维算子为 H_x:E'_x→E'_(Φx)，反向为 J_y；它们作为沿实际中间底点的有限环境算子复合光滑，在真实纤维互逆。此论证的紧支撑只在底上；若改用全丛总空间描述，π⁻¹(K) 一般不紧，粘合仅用其闭性。固定库的 contMDiff_of_locally_contMDiffOn 可用于上述环境值开片粘合。

### 3.4 拉回终端小球，并继续使用原截面

先在 p₊ 的框球内选 y≠p₊，取同一球内更小的闭欧氏球 B，包含 y,p₊ 于内部、避开其他零点，并使两点间直线及两端短延长有余量。前述 Φ 固定 F∪{p₊} 的邻域并满足 Φ(p₋)=y。D=Φ⁻¹(B) 是真正嵌入闭坐标盘，恰含两个原零点 p₋,p₊。终端坐标图与 Φ 的复合给 D 的实际底坐标。

若终端球的框为 R⁰_y,c⁰_y，则拉回框可取

\[
\widehat R_x=J_{\Phi x}R^0_{\Phi x},\qquad
\widehat c_x=c^0_{\Phi x}H_xQ_x.
\]

这两个字面光滑映射满足 \widehat c_x\widehat R_x=I、\widehat R_x\widehat c_x=Q_x（后式在整个环境成立）。原截面的坐标是 \widehat c_x\widetilde s'(x)，不是原截面在 Φx 的取值。因而两个根确实是原零点；不会把 y 处旧截面的非零值误认作零。拉回直线给所需实际嵌入轴，在两个端点外保留正长度；无需假设任意弧的管状邻域已经形式化。

整个盘连通，在同一坐标与同一纤维框下，真实相对指数和坐标雅可比行列式的符号只差一个连续非零行列式的公共符号。因此这两个坐标零点的雅可比行列式异号，不要求全流形或 E' 分别可定向。

## 4. L27 的实际两零点构造：首列、余列和一条固定比较管

将上述轴坐标正规化为 (t,z)∈ℝ×ℝ^(n−1)，原零点为 (−1,0),(1,0)。在闭盘内部取 J=[−1−a,1+a] 及紧横球，使整个柱体仍在实际框域内。记原截面坐标为 f(t,z)，在此域恰有这两个简单零。所有下列矩阵都作用于这个固定纤维模型。

### 4.1 连续非零轴商

令 h(t)=t²−1。在非根处定义 g(t)=f(t,0)/h(t)，两根处置
g(t_i)=∂_t f(t_i,0)/h'(t_i)。一维差商 dslope 的实际连续延拓给 g 连续；例如在 t=−1 附近用 dslope(f_axis,−1)/(t−1)，在 t=1 附近用 dslope(f_axis,1)/(t+1)，两者在相应穿孔邻域都等于原商。f 轴上无其他零；简单根的 Df 可逆使 ∂_t f(t_i,0)≠0，故 g 在整个 J 处处非零，且 f(t,0)=h(t)g(t) 包括根在内。

定义两个指定根框

\[
P_i=Df_{(t_i,0)}\,\mathrm{diag}(1/h'(t_i),I_{n-1}).
\]

它们第一列为 g(t_i)。原 det Df 两号相反，而 h'(−1)=−2、h'(1)=2 两号也相反，故 det P₋ 与 det P₊ 同号。此处只需 g 连续，不需引入全阶 Hadamard 除法。

可复用：[dslope_same、sub_smul_dslope、continuousAt_dslope_same](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/DSlope.lean#L39)。

### 4.2 不作逐点任选的连续首列运输

取 t_*=−1，以 P₋ 为初始框。紧 J 上 a₀=min‖g‖>0。一次由一致连续性选 δ₀>0，使参数差小于δ₀时向量差小于a₀/2，再选固定正整数 m>diam(J)/δ₀。对每个 t 及 j=0,…,m，设 t_j(t)=t_*+j(t−t_*)/m，v_j(t)=g(t_j(t))。整个采样都在 J，且相邻内积严格正。令

\[
T(v,w)x=x+\frac{\langle v,x\rangle}{\|v\|^2}(w-v),\quad
\det T(v,w)=\frac{\langle v,w\rangle}{\|v\|^2}>0,\quad
T(v,w)v=w.
\]

其逆是 x↦x−⟨v,x⟩(w−v)/⟨v,w⟩。按实际作用顺序定义
C₀(t)=T(v_(m−1),v_m)\cdots T(v₀,v₁)P₋。它连续可逆，第一列恒为 g(t)，且 C₀(−1)=P₋。选择同一个有限 m 覆盖整个 J，避免参数相关选择发生跳变。秩一行列式就是已发 LinearMap.transvection.det 的 1+ℓ(v) 公式。

### 4.3 余列路径的有限矩阵分解

H=C₀(1)⁻¹P₊ 固定 e₁，故 H=[[1,b],[0,D]]，其中 D∈GL(n−1,ℝ)，且 det D>0。写 d=det D>0，取 H_d=diag(d,1,…,1)，则 S=DH_d⁻¹∈SL(n−1,ℝ)。正对角路径 H_d(s)=diag(1−s+sd,1,…,1) 在0≤s≤1始终可逆。

固定库的 Matrix.SpecialLinearGroup.diagonal_transvection_induction' 将一般 SL 元素归约到乘积、初等剪切和双坐标 diag(c,c⁻¹)。每个剪切有路径 I+sαE_ij，行列式恒1。双坐标块使用 Matrix.diag2_decompose 的六剪切恒等式，并须实际嵌入选定 i,j 两坐标、在其余基向量上验证恒等；该库声明字面只针对 Fin 2，不能直接称为已有通维版。把每个剪切系数同时乘 s 给双坐标块路径，归纳中的乘积以点态乘积连接。这里 n≥3 保证 k=n−1≥2，支付通维归纳的 Nontrivial 坐标类型。

因而得到连续路径 Ŝ:[0,1]→SL(n−1,ℝ)，Ŝ(0)=I、Ŝ(1)=S；令 D(s)=Ŝ(s)H_d(s)，再取 H(s)=[[1,sb],[0,D(s)]]。取连续夹断时间 θ(t)=min(1,max(0,(t+1)/2))，置 A(t)=C₀(t)H(θ(t))。A 连续可逆、首列 g(t)，并且 A(−1)=P₋、A(1)=P₊。本构造不要求 A 对 t 可微。

可复用：[实际秩一行列式](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Transvection/Basic.lean#L633)；[通维对角/剪切归纳](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L708)；[Fin2六剪切式](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L777)；[矩阵乘法连续](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Instances/Matrix.lean#L154)。

### 4.4 同一 q 在同一比较管上的两种估计

令 q(t,z)=A(t)⁻¹f(t,z)，m(t,z)=(h(t),z)。整个轴上 q(t,0)=h(t)e₁。在两根处，D_z(π_⊥q)=I；D_z q=A(t)⁻¹D_z f 联合连续，所以在两根附近、缩小横球后有

\[
\|\pi_\perp q(t,z)-z\|\le\tfrac12\|z\|.
\]

这是沿横线段 [0,z] 的均值估计，使用 π_⊥q(t,0)=0。对 J 中离开两个小根区的剩余紧集，|h| 有严格正下界；再一致缩小同一个横球，使 q₁(t,z) 与 h(t) 同严格号。由此取得一个共同开比较管 W，既含整条闭轴段 [−1,1]×{0}，又使以下结论在全部 W 成立：任意0≤λ≤1的凸组合 q_λ=(1−λ)q+λm 只有原两个零。在根区，横分量估计使零必有 z=0；其余处首分量是两个同严格号数的凸组合。轴上 q_λ=h e₁，与λ无关。

所有插值截断的闭支撑必须放在 W 内。不能只在两个根附近验证横导数估计，再把任意宽管上的插值称为无新零。A 只连续仍足够，因为这里仅使用 z 方向导数与联合连续性；最后由下一节作真实相对平滑化。


## 5. 保持真实领圈的无零修改和平滑化

### 5.1 两个截断和轴上抬升

令 K_axis=[−1,1]×{0}。在4.4的比较管 W 内选有界开集
K_axis⊂V₀⊂⊂V₁⊂⊂V₂⊂⊂V₃⊂⊂W，所有闭包含均严格落在下一个开集。用 exists_contDiff_support_eq_eq_one_iff，分别取

- λ 的普通支撑为 V₃，值一闭集为 cl V₂；
- χ 的普通支撑为 V₁，值一闭集为 cl V₀。

两者光滑且取值 [0,1]。因此 χ=1 于整个闭轴段的开邻域，
tsupport χ=cl V₁⊂V₂⊂int{λ=1}，而 tsupport λ=cl V₃ 紧含 W。实际应用这里区分普通 support 与闭支撑 tsupport，不把“函数在闭集上为零”误写为闭支撑与该闭集分离。

先取 q_λ=(1−λ)q+λm，再取固定 K₁>1，令 q_new=q_λ+K₁χe₁。在 χ≠0 的区域 λ=1，故横分量恰为 z；可能的零只能在轴上。轴段 −1≤t≤1 上 h(t)+K₁χ(t,0)≥K₁−1>0；轴段外 h(t)>0、χ≥0。χ=0 的地方 q_new=q_λ，4.4已证明其仅可能在原两根为零，而这两根 χ=1，矛盾。所以 q_new 在 W 无零。

必须乘回同一个 A(t)：在 W 令 f_new=A(t)q_new，W 外沿同一框取原 f。因 λ=χ=0 的外领圈上 q_new=q，f_new=f。变化量 w=f_new−f 的闭支撑紧含 W。A 仅连续时 f_new 连续；在实际较大框域 U 中 f_new 无零，因为 U 原来恰有这两个零，W 外保留原 f。所有其他旧零都在 U 外。 此处 U 可在第3.4节的实际拉回框域中再与 M\F 相交，F 为该步其余有限闭零集；D∩F=∅，故仍包含整个实际盘及所需外领圈。下文的 U 同时表示这个域的欧氏坐标像。

可复用：[两个精确支撑截断](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/PartitionOfUnity.lean#L790)。不用给 θ 或 A 额外光滑前提；下一步负责实际平滑化。

### 5.2 只对变化量作保持支撑的近似

在框的欧氏开域 U 中，w=f_new−f 连续且闭支撑紧含 U。将 w 零延拓到全 E_n，记 w_E。它在 U 上连续，在 cl V₃ 的开补上恒零，两片相容；也可直接用 HasCompactSupport.continuous_extend_zero，其 tsupport 延拓公式把支撑放在同一个紧集内。

令 C=tsupport w_E，C 紧含 U。本实际双零点情形，两个旧根原 f=0 而 f_new≠0，因此都在 support w_E，故 C 非空。一般空变化量分支可直接保留原截面。对本情形取

\[
m_0=\min_{x\in C}\|f_{\rm new}(x)\|>0,\qquad \varepsilon(x)=m_0/2
\quad(x\in E_n).
\]

f_new 只需在 U 内定义；取最小值的 C 完全包含于 U。ε 是全模型上的常数正函数，不在流形其他旧零处使用可能为零的半范数误差。

固定 Continuous.exists_contDiff_approx，取阶数∞、输入 w_E、此 ε，给出全 E_n 上光滑 \widetilde w，并且
dist(\widetilde w(x),w_E(x))<m₀/2、
support \widetilde w⊆support w_E。靶仅需实范数空间；源有限维实范数空间，定理本身不要求另加 CompleteSpace 靶或抽象向量丛近似。最后只在 U 上令 f_sm=f+\widetilde w。

C 内 ‖f_sm‖>m₀/2，在 U\C 上 \widetilde w=w_E=0，所以 f_sm=f=f_new，无零。把 C 经实际坐标图送回 M 得闭紧集；在其开补取原截面，框域内取 \widehat R_x f_sm。两式在开重叠逐点相等，因为所有变化量在 C 外为零。实际局部框保证 \widehat R_x f_sm∈E'_x，所以 N' 的正交与同一正常空间条件都保持。每个其他旧零有整个开邻域取原截面，其导数和指数也不变。没有把一般向量丛截面的光滑近似当作已装定理；固定 SmoothApprox 文件仍将那一推广列为 TODO。

可复用：[零延拓及其支撑](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Algebra/Support.lean#L320)；[欧氏空间上保持普通支撑的光滑近似](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothApprox.lean#L130)；[该文件的向量丛TODO边界](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/SmoothApprox.lean#L55)；[实际开片光滑粘合](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L932)。

### 5.3 有限减少零点，最后才归一化

起始5.1之前的各分支相对指数和均为0，所有零简单且总数有限。只要某个分支仍有零，指数只取±1使其正负零点数相等，因而可在该分支选相反一对。第3–5节消去这一对，其余所有零点连同开邻域和局部符号不变，零点总数精确减少2。以有限零点数归纳，得到全 M 上实际光滑非零截面 v∈E'。不同次的盘可以相交；每次只要求避开当前其他零点，并保持当前截面的外领圈，无须事先选全部盘两两不交。

最后令 S'=v/‖v‖。点态 v≠0 和欧氏范数在非零点光滑给全局光滑、范数1。v∈E' 给 S'∈normalSpace i⁺、⟨N',S'⟩=0。各次消去期间都保留原实际领圈值；最后全局归一化是为最终单位结论，不声称它继续保留原来非单位截面的领圈值。M 为空时截面断言逐点为空，B02 入口也允许该情形；任何需要选点的分支只在实际有零时执行。

这完成的是“给定此实际有限简单零截面、各分支有零指数和 ⇒ 同一个真实 E' 中有实际光滑非零截面”的构造性数学推导。就每一次消去而言，归一化当步得到的无零盘截面，在该盘外领圈等于当步旧截面的归一化；收缩这个盘给该实际边界映射的零伦。不要求后续相交的消去盘保持早先所有盘的边界值。它不自动提供一般任意 sphere map 的 degree-zero 分类，也不以未编证明替代原公共定理。

## 6. 已有 L29/HB 消费者：一次选择，同一个 i⁺

### 6.1 不再重建已完成的切向消去

把上述实际 N',S' 直接传给
NewBatch02.exists_formal_monomorphism_of_two_normal_fields，令其 binder b=i⁺。
接口逐字要求：紧的全 E_n 模型光滑流形，n≥2，同一个 b 的光滑性和逐点 mfderiv 单射，两个环境场均光滑、范数1、互相正交，并同时属于 normalSpace b x。该叶没有额外 T2Space、定向、连通或 Nonempty 前提；上游本构造仍保留其必要的 n≥3 和 Hausdorff 条件。

它一次返回同一
c:TwoColumnCoordinates (2n−1) N' S'
及 G_x:T_xM→L[ℝ]E_(2n−1)，满足：

- (x,v)↦G_xv 在真实 TangentBundle 上光滑；
- 每个 G_x 单射；
- c.synthesis x (G_xv)=mfderiv i⁺ x v；
- ⟨G_xu,G_xv⟩=inducedMetric i⁺ x u v。

构造中的 G=c.synthesis.adjoint∘di⁺，但公开存在头保证的是上述同一 c/G 的重构和 Gram 字段；不把 proof 内部 let 擅自加成存在头字段。再用 Reference.inducedMetric_linear_isometry 得 inducedMetric i⁺=inducedMetric i，因此形式 G 确实保留原 i 的诱导形式。这不是任意给定 g 的等距结论。

来源：[B02实际两法场入口](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/NormalImmersionCancellation.lean#L25)；[同一分析算子和重构](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/TangentCancellation.lean#L18)；[两列连续坐标](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/TwoColumnCancellation.lean#L119)；[实际等距后复合的微分和度量](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Reference/CriticalSeed.lean#L20)。

B02 的 omitted-antipodes 及 hyperplane frame 已支付两次严格维数消去；它从同一光滑单位场得到一个被 ± 两点都遗漏的直径，并有紧性统一分母余量。无需再实现一般 Sard、Householder 或重复全丛相消。[已发遗漏直径](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/OmittedDirections.lean#L19)；[同一超平面坐标](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/HyperplaneFrame.lean#L125)。

### 6.2 后发 HB3/HB4 已支付形式注入到实际浸入

加源 T2Space 后，exists_immersion_of_tangent_monomorphism 接受同一个 G 的真实 TangentBundle 光滑求值和单射性，并在严格正余维得到实际光滑浸入 u:M→E_(2n−1)。给定形式截面的底映射为0、其形式导数按标准识别等于 G，已有明确字段；随后 h-principle 返回实际 u，仅保证光滑和 du 单射，公开头没有 du=G 或 u*e=i*e。不得在这一步保留未被定理保证的 Gram 等式。

若只消费两法场，exists_horizontal_immersion_of_two_normal_fields 直接完成以上步骤；若还要保留原 c/G，则先一次选择 c/G，再直接调用实际浸入入口。对任意指定的光滑正定 g，一次调用 exists_short_horizontal_immersion_of_two_normal_fields 会返回其自己选择的共同见证 (u,t)，t>0 且 g−(tu)*e≥g/2；该存在头不绑定先前已经选定的 u。若已经从固定 c/G 得到某个 u，应直接调用 Reference.exists_scaled_short_immersion g u hu hi，以保留这个 u 并选择 t。这里的 g 与原 i 的诱导度量相互独立。

来源：[真实形式导数字段与实际浸入](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/ImmersionAdapter.lean#L37)；[两法场直接适配及指定度量短化](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/NormalImmersionAdapter.lean#L22)。；[保留已选u的实际短化入口](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Reference/MetricReserve.lean#L327)。

### 6.3 若目标是临界维严格短种子，直接保留同一个 G

n≥7 时，把同一个 G、其光滑求值、单射性和独立给定 g 传给 exists_strictly_short_critical_embedding_of_tangent_monomorphism。它返回同一 F:M→E_(criticalDim n) 的光滑性、闭嵌入、导数单射，以及

\[
g-F^*e\ge \tfrac14 g
\]

和同一对 cb,db 对 F 及既定高度读数的 heightMargins。无需为该结论先另选一遍 HB4 的短水平浸入。此入口只完成严格短种子；等距修正、同一最终 F 的嵌入保持和主定理阈值仍属后续原 owner 的义务。

[真实临界维种子入口及完整头](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/CriticalSeedAdapter.lean#L14)。

### 6.4 B10 桥的适用边界

若上游仍交付本征 (normalSpace i x)×ℝ 的实际截面，用 B10 stabilizedNormalFiberMap 和 contMDiff_stabilizedNormalSection 将同一截面送到 normalSpace i⁺；其光滑前提是原真实总空间光滑性，不能由点态纤维存在替代。若只交付两支独立场，才需 B10 SmoothTwoFrame 正交化。本文已经产生两支环境值正交单位场，所以二者可直接越过。若另要保留 L28 的整套 TM⊕E₀⊕triv² 平凡化，B10 的稳定丛相消链可消费实际给定的 E₀ 及其光滑稳定平凡化；它不凭两场存在就自动生成这些原输入。这不是获得本次 G 的必要新增工作。

[同一稳定截面到环境列](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch10/StabilizedNormalSections.lean#L81)；[仅两列的光滑正交化](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch10/SmoothTwoFrame.lean#L42)。

## 7. 细粒度实现顺序及仍未编译的接缝

以下行是本文内的实现拆分，均归原 Reference/B02/B10 既有责任，不是新增 B01 认领或拟公开名。

| 本文步骤 | 实际输入 | 应产出的独立可验证目标 | 主要复用与剩余装配 |
|---|---|---|---|
| 1.1 | 同 i⁺、实际 N' | Q 为真 E' 投影、秩 n、光滑 | smooth normal projection、rank-one、投影唯一性、正交维数 |
| 1.2 | Q 和单一锚点等距 B₀ | 同 U 上 R,c；cR=I、Rc=Q | 可逆开性、固定空间求逆；range/rank 识别 |
| 1.3 | 旧 ν_i 投影列 | 真光滑等距框 F_x | 正 Gram 根归一化与实际 selfAdjoint 坐标 |
| 2.1 | 避零框球、原 s | s_flat，无新增零，开领圈原值 | 实际半空间、光滑截断、全域粘合 |
| 2.2 | c,r₀,R,Q | B、全范数式、两个根、完整导数 | smoothTransition、有限维微分 |
| 2.3 | 同 F_x,w,N' | 两实际指标及旧指标不变 | 零处移动框项消失、同一增广行列式 |
| 2.4 | 逐分支 e=0/Even e | 同一 N' 和各分支零总指数截面 | 有限泡、整数偶性；不消费一般度分类 |
| 3.1 | 开连通分支、有限禁点 | 同一个 Ω 连通开，含 p₋ 与 y，避 p₊ 和 F | 穿孔模型、开球图、有限归纳 |
| 3.2 | 真框球、χ、小 d | 同 φ 和同 φ⁻¹ 光滑、外恒等 | ApproximatesLinearOn、dilatransvection、inverse smooth |
| 3.3 | 同 R,c,Q,φ | 真纤维 L/L⁻、有限搬移 Φ/H/J | 环境算子粘合、开轨道与有限字 |
| 3.4 | 终端真球和有限 Φ | 恰含二旧零的 D，双向拉回框 | \widehat c\widehat R=I、\widehat R\widehat c=Q |
| 4.1 | 实际 f 的两简单根 | 非零连续 g、指定 P₋/P₊ 同 det 号 | dslope，实际 h' 与完整 Df |
| 4.2–3 | 同 g,P₋/P₊ | 一条 A(t) 同首列、同端点 | 固定有限采样、秩一运输、两坐标六剪切嵌入 |
| 4.4 | 同 A、同 f | 共同 W 上任意截断插值无新零 | 横导数联合连续、紧轴离根下界 |
| 5.1 | 同 W 和严格嵌套截断 | 连续无零 f_new，变化紧含 W | λ=1 区内的轴向抬升；乘回同 A |
| 5.2 | 实际变化 w | 真光滑无零修改，原外领圈不变 | 零延拓、保持普通支撑近似、同框重构 |
| 5.3 | 每分支指标0、有限简单零 | 同 E' 中光滑非零 v，再得单位 S' | 两两减少的有限归纳、最后归一化 |
| 6.1–3 | 同 i⁺ 的实际 N',S' | 同 c/G，再可取真实临界短种子 | 已编 B02/HB 消费，不重建已验收链 |

真正仍需原生 Lean 支付的是上述新装配，包括实际 normal/frame 类型转换、有限球与开轨道包装、通维两坐标恒等式、连续 A 的横向微分估计、支撑的实际图运输、每一步原截面的重构及有限零集更新。本文件没有新 Lean 证明体，不能据此把任何一行状态改成“已编译”。原 L23/L26/L27 的一般度数合同若保留为依赖，仍须另行实现；若主证明采用本文实际双零点构造，应如实在原 owner 的 DAG 中替换该依赖，而不是谎称一般分类已闭。

新 B10 T25 已在协调 Issue 单独登记，负责纯欧氏“真实一阶参数满射 ⇒ 同一参数几乎处处全部材料零点正则”。本包不领取或实现它，不把它的候选当已编依赖，也不侵入原 #2 的实际法丛族与共同参数装配。AH39 四候选保持原样，无 A4 或新增一般包装器。

## 8. 历史原生验证、本轮执行边界及继续工作

root 与 reuse 分别按固定 main 619dcf6f9a936f32c7994b262266af2cfe5f66a8 全文取得 B02 两包14源和11个原始日志；root逐件重算Git blob、UTF-8 SHA256并核清单，全部相符。早包 validation.json 的8源、3执行记录包括显式 Axioms target（2973 jobs）、默认 build（2608 jobs）、strict Axioms；后发 adapter-prepublication/manifest.json 的6源、8执行记录包括显式 target（3092 jobs）、默认 build（2608 jobs）和六个逐源 strict 命令。11份日志均以 EXIT 0 结束。35项和12项原始公理输出的名称、顺序及公理列表分别与各自清单完全一致，均仅列 propext、Classical.choice、Quot.sound。这些是旧执行记录，不计作本轮运行，也不冒充整个主定理的依赖闭包检查。

早包的 unclosed_inputs 中“形式单射到实际浸入”已由后发 HB3/HB4 完成；不得照抄为当前仍缺。仍缺的是实际两正常场生产以及主定理其余原几何/分析链。默认 CriticalEmbedding 入口仍仅导入 Foundations.Target 的命题定义，默认 build 通过本身不等于 Theorem1 合龙。

[早包真实清单](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/validation.json)；[35项原始strict输出](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/Logs/lake-1796487737122603852-2.log)；[后发真实清单](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/Logs/adapter-prepublication/manifest.json)；[12项原始strict输出](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch02/Logs/adapter-prepublication/07.log)。

本轮原执行器最近一次轻量恢复检查：2026-12-06 07:41:44–07:41:47 UTC，在原 cwd 请求 pwd，仍于创建进程前 HTTP502；没有进程、退出码、Lean/Lake/type/axiom 命令或新原生验收。未借用/创建另一执行环境，没有CI代跑。恢复时继续原共享锁、单进程、固定Lean/Mathlib/globalEmbedding、实际源hash与完整类型/公理门。实际恢复前不将静态审查或数学证明计作编译。后续较新检查只在STATUS中追加真实时间，不倒改本段历史。

固定版本仍为 Lean4.35.0，Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679，globalEmbedding3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b；全部复用已在原 lakefile 接入，本文不改Lake、toolchain、公共目标或他人路径。SOURCE_EVIDENCE记录选定完整源码与历史日志的身份和数量，不能把这份定向盘点称为全导入闭包。

本次交接、发布、独审或离线均不作为停止点。原三直属继续向下一个尚未装配的真实几何/分析输入推进；保持原租约和轻量手动恢复检查，无新团队、孙代理、分支、强推、定时汇报或自动唤醒。
