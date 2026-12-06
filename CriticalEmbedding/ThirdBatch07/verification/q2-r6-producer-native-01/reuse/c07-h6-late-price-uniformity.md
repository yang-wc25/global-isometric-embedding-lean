# H6/H7 的后价如何穿过最后一次绝对缩尺

固定原稿 `60a95780c6dbbfca98a43b67b6837965cf17ff1d`，TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`。沿用 finite entry grade 和图上真正的普通、脉冲及终端安装。以下把前一份数值接线中乘以误差的有限价格和称为 \(A_{\rm late}(C)\)。原稿 2211 行的 \(A_C=\operatorname{diag}(1-\ell_i+\ell_i/C)\) 是归一形状左乘子，两者须分开记账。

## 选参和同场缩放

先定有限阶、ε、紧窗口、前价 \(K_0\) 和严格余量 \(h_0\)。取 C 付 \(K_0/C^2\) 和左乘子比较，再定有限后价的**统一上界**，再选 \(\delta_1\)、依次从末层向前的比率、初始幅度 A 和 H2 的 u，最后缩 \(r_0\)（TeX 2219–2289）。写 \(T_i=\prod_{j\le i}t_j,\ r_i=r_0T_i,\ \mu_i=AT_i,\ L_*=A/r_0,\ s=r_m,\ \mu=AT_m,\ P_i=\prod_{j>i}t_j\)。对任何已冻结的 A、比率及 u，令 \(r_0'=\lambda r_0\)，则 \(r_i'=\lambda r_i,\ s'=\lambda s,\ L_*'=L_*/\lambda,\ \mu_i'=\mu_i,\ s'/r_i'=P_i,\ L_*'r_i'=\mu_i\)。这保持强度、宽比和尺寸许可。实际角 \(\psi_i(c+s'y)/r_i'\) 可变，前层图和运输也随之重建。需要在每一新的 \(r_0'\) 上对应该图的同一组场应用估计，并对图心和所有旧角统一。

对任一个这样构造的历史，\(\Phi_s(y)=c+sy\)。对实际光滑物理场 \(q\)，\(D^k_y(q\circ\Phi_s)=s^k(D^k_xq)\circ\Phi_s\)。对 \(k\ge1\)，旧角的系数为 \((s/r_i)s^{k-1}D^k\psi_i\)，终端角的系数为 \(s^{k-1}D^k\Psi\)。所有纯终端一阶角链的乘积均可保留为主价。若某一层真正的轮廓满足 \(r_i^k\|D^k U_i\|\le H_i(C)\)，则它的物理位置增量 \(r_i\mu_iU_i\) 在终端位置单位的 k 阶导数价为 \(H_i(C)\mu_iP_i^{k-1}\)。\(k=1\) 只付 \(H_i(C)\mu_i\)，\(k\ge2\) 等于 \(H_i(C)\mu P_i^{k-2}\)。真实脉冲还有 \(r_i\mu_i^2\) 倍的切向同伴，其相同缩放多一因子 \(\mu_i\)（TeX 2150–2187、2264–2274）。上述等式对各次实际构造分别成立。 进一步，记 \(N_sF(y)=[F(c+sy)-F(c)]/s\)，则对同一个中心和实际 F 有 \(N_sF(y)=P_i^{-1}N_{r_i}F(P_i y)\)，故在同一物理评估点 \(D^{j+1}N_sF(y)=P_i^j D^{j+1}N_{r_i}F(P_i y)\)。直接用 `Bridges.lean:31` 定义与 `NativeJets.lean:27` 的局部 ContDiffAt 精确导数式。

## 三类后价

| 价格 | 允许依赖与取得途径 | 若只给单场证书，尚需的输入 |
|---|---|---|
| R11 的 \(Q_{a\ell}(C)\) | 固定 C 之后，给每个真 signed coefficient 的旧物理因子 \(q_{a\ell}\) 定一个统一界，\(r_{a\ell}^k\|D^k q_{a\ell}\|\le Q_{a\ell}(C)\)，\(1\le k\le J+1\)。值价及固定终端频率的周期导数价在 C 前支付。慢物料与旧角导要按实际宽度，宽度 \(r_{a\ell}\) 不可大于其最快旧振荡所允许的宽度，或须给明确的可比常数。 | 已选的 signed 表在开缓冲区或每个观测点邻域的表达、统一值价、后选原始正阶价以及 \(s/r_{a\ell}\) 同步小。对形式慢物料/旧角，可在紧物料和全部旧角上先取有限 sup，再用链式法则；涉及实际运输的部分需 H6 的同史界。|
| 旧单位法列 \(Q^{\rm col}_a(C)\) | 单位长度给零阶 1。设原始正阶 \(r_{\rm prev}^k\|D^kV_a\|\le Q^{\rm col}_a(C)\)，则在终端宽度有 \((s/r_{\rm prev})^k Q^{\rm col}_a\le t_m Q^{\rm col}_a\)。有多个旧宽时用各自宽度。 | 必须是实际搬运到 \(F_{m-1}^{(r_0)}\) 的同一列。带间隙的紧 first-jet 类上 polar 函数各阶有统一界；还须真实底层 first-frame、脉冲及被搬运列的原宽正阶界，及每步增量保持 gap。仅有列长/法向性不能控制转动速度。|
| \(A_{\rm late}(C)\) | 是将同一批已统一定价的常数代入有限个加法、乘法后的常数。例如 R9 的 \(t\) 价为 \(H^3(3A_mD_p+2B_0B_1+B_1^2)+\Lambda W^2\)，\(\mu\) 价为 \(H[2H_1(A_m+D_p/2)L_t+L_t^2]\)。\(H=2^J,H_1=2^{J+1},W=\sum M_iP_i^{\rm tr}R_i,A_m=d\Lambda W,B_1=\sum B_aQ_a^{\rm col},D_p=B_0+B_1\)；\(P_i^{\rm tr}\) 为运输价格，与尾比 \(P_i\) 不同。R10 的同 old 一阶映射的 J-jet 价也为其中一个输入。 | 需 R9/R10 的真材料/切向原始价、真实旧图导数的椭圆下界和高阶上界、H6 同史的旧误差等。模型参数固定后可统一的后价能入 \(A_{\rm late}(C)\)；依赖最后才选的 u 或 r₀ 的裸高阶范数只可和明确的正次绝对尺度一起估计。|

反选时预先取 \(0<\delta_1\le1\)，所以各 \(0<t_i\le1\)。共同可取 \(\delta_{\rm amp,col}=(1+\sum_{a,\ell}Q_{a\ell}+\sum_a Q_a^{\rm col})^{-1}\) 或更小的正数。δ 在 C 后、比率前，各实际原宽还要验证 \(s/r\le\delta\)。\(A\le1\) 给 \(\mu_i\le t_i\)。H6 使用同批常数迭代有限次，\(P_i^{-2}(e_0+\sum_{j\le i}(t_j+\mu_j))\le(1+2i)\delta_1\)。\((\mu_i/\mu)^2=P_i^{-2}\) 正是旧度量误差在末层的换元。固定比率时缩小 \(r_0\) 不会进一步压这两类后价所乘的 \(t_m\)。

若实际慢系数恰为 \(q(x)=G_C(x,\psi_1(x)/r_1,\ldots,\psi_p(x)/r_p)\)，可把上述 \(Q(C)\) 算成先定的数。要求 \(G_C\) 在相应物料开邻域光滑，所有角方向周期，在物料紧块与完整角环面上的 j 阶 Fréchet **算子范数**由 \(S_j(C)\) 控制。各 \(\psi_i\) 固定，所需导数在紧块有界，且真实 \(r_q\le\min(1,r_1,\ldots,r_p)\)。取 \(U_k=\mathbf1_{k=1}+\sum_i\sup\|D^k\psi_i\|\)（取与此和界相容的标准积范数）。因 \(r_q^k/r_i=(r_q/r_i)r_q^{k-1}\le1\)，组成映射的 k 阶原宽价 ≤\(U_k\)。Faà di Bruno 各分划 \(\pi\) 的导数次序之和为 k，从而可以取
\[
Q(C)=\max_{1\le k\le J+1}\sum_{\pi\in\Pi_k} S_{|\pi|}(C)\prod_{B\in\pi}U_{|B|}.
\]
若 \(G_C\) 或 \(\psi_i\) 还含随后才定的 A、比率或实际运输，须先证其相同的全族算子/相位界。若读入一个真旧场作为额外物料，应在 \(U_k\) 中加入其真实原宽各阶价格；其零阶值须保持在上用紧块。单个周期角、给定旧物料价格的版本可复用 `PeriodicNativeJets.lean:27` 的 `exists_native_field_ceiling`。上述多角公式给数学调用图，没有新增 Lean 声明。

## 已有 Lean 接口能给什么

以下行号属于 `CriticalEmbedding/Installation/`。原始源码逐字核所在固定树 `d168aac74c00c613596481203a011b8d9bff09c8`。

- `UniformInitialShape.lean:34` 的 `exists_initialGraph_all_orders_coupled_shape` 先给嵌入高度、\(g'\)、有限图族与统一第一喷射类 B、a，后对每个满足 `c1Realizes` 及 `approximationContract` 的同一水平 f、对每个 \(L_H\ge0\) 给 \(A_0,C_{H2}>0\)。再对满足 \(0<A<A_0,L_HA^2\le1/4\)、\(H(A)\) 光滑对称且逐点 debit \(\le L_HA^2g'\) 的 H,A，对每个固定 \(\mu,\varepsilon_*>0\) 选出 \(\eta>0\) 和**同一**光滑 u、\(F_0\)。对这一个 u，才有每一 \(J'\) 的共同 \(s_0>0\)，同时覆盖所有图心、\(0<R\le s_0,0<\tau\le1\)、单位球上的 \(s=R\tau\)。结论同时控制 firstJets、真实二形与绝对原始 \(j+2\) 阶位置分别除 \(A\tau\) 的界、较高位置除预定 \(\mu\) 的界，以及慢残差除同一个 \(\mu^2\) 的全 \(J'\) 阶界。单次调用时取 \(\mu=AT_m\) 为终端幅度，\(\varepsilon_*\) 取初始误差与终端慢误差预算的最小值，\(J'\) 取所需储备阶。随后在该 u 上取 \(R=r_0,\tau=T_i\) 得 \(A\tau=\mu_i\)，取 \(\tau=1\) 得初始二形界，取 \(\tau=T_m\) 得终端慢误差。逐层替换预定 \(\mu\) 可能选出不同 u。这里 \(L_H\) 是 H2 慢 debit 的基数，物理斜率为 \(L_*=A/r_0\)。这个点值喷射界给在闭单位球上。应用要求 JetBudget 的定理时，所用开缓冲区需落入实际光滑图域，相应点像须在指定紧块内。这条有条件的初始家族定理不提供水平 f、H2 contract 或 H5 debit。
- `NativePhysicalShapeJets.lean:25` 的 `exists_physical_shape_jets` 固定 J、相位、紧块、\(b>0,R\ge0\) 后给 \(K,\delta>0\)，然后**所有** \(L>0,0<s\le\min(1,r),Ls\le\delta\)。对缓冲中真实光滑物理 F、a、e、p，须给 \(dF\) 的下界 b、\(r^j\|D^{j+1}F\|\le R\ (j\le J+2)\)，a/e/p 的 J+2 阶原宽价、\(r^j\|D^{j+1}\phi\|\le R\ (j\le J+1)\)，以及实际 \(M\) 和 \(\operatorname{oldRowError}(F,c,s,L,M)\) 在同一 O 上的 J 阶 JetBudget。它给同 F 的价 \(K(e_{\rm old}+s/r+Ls)\)。取 \(L=L_*,s=r_i,r=r_{i-1}\) 容许 \(L_*\to\infty\)，其 R 仍须由此前 H6 同史原宽类供给。`NativePhysicalCircleJets.lean:47` 固定原宽价后给真 degree-J 圈度量预算，含同域法向、正交和实际成对旧行前提。`PulseNativeProfileJets.lean:40` 在任一新尺度/偏角前给真脉冲价，规定同一物理 raw tuple 的原宽界。
- `UniformPolar.lean:96,106` 的紧类是 \(\mathrm{firstJets}(B,a)\times\overline B(0,a/6)\)，给 polar remainder 对**输入**的全阶微分上界。`PulseRotationBudget.lean:167` 在输入正阶价 D 后给实际旋转外函数的复合界；必须核实 raw 的 jets。 `NativePhysicalRadialJets.lean:20` 的 `prior_field`、`NativeCircleJets.lean:101` 的 `previous_width_positiveJets` 把实际原宽价转成带 \(s/r\) 的终端正阶界。`NativePhaseJets.lean:45,107` 分别给正阶相位缩放和全偏角周期预算。
- `PulsePhysicalStage.lean:78,101,114` 将实际物理脉冲与其同中心 native map、所有正阶导逐式关联。`ActualMetricHistory.lean:113` 给实际历史的全阶度量望远镜等式，保留相邻真图和 \((\mu_i/\mu)^2\)。它们可用于验证同场，不单独生成预算。

### 数值界与正则定义域

一般 `JetBudget J nativeScale O S f B` 在开 O 上需实际 \(C^J\) 正则，数值价只在 S 上。对选定光滑初始图及浸入可取 \(O=\Phi_s^{-1}(e.\mathrm{target})\)，若还用其他物理场便交其实际开域。缓冲定理使闭单位球 \(S\) 的点像落在 \(\operatorname{interior} K_i\subset e.\mathrm{target}\)。若须在同一 O 全体控制初始二形/高阶位置，\(O=\Phi_s^{-1}(\operatorname{interior}K_i)\) 可用。`InitialShapeScale.lean:45` 的 `exists_finite_coupled_initial_shape_radius` 和 `InitialPositionScale.lean:47` 的 `exists_finite_coupled_initial_position_radius` 对**已选同一** F₀、有限紧图块给共同绝对半径，对所有原像落在紧块的观测点成立。初始二形要求实际浸入及光滑 maximal chart，初始位置要求该图和光滑性。

若同次调用 `UniformInitialShape.lean:34` 即欲获得在更大开球上的全部数值界，取 \(2r_0\le s_0, R=2r_0,\tau=T_i\)，对 \(\|y\|<2\) 用观测点 \(y/2\)，对应同一物理点 \(c+sy=c+2s(y/2)\)。由 `InitialShapeRadius.lean:112` 的 `iteratedFDeriv_nativeSecondFormArray`，j 阶二形从宽 2s 改回 s 时乘 \(2^{-(j+1)}\)；由 `NativeJets.lean:27`，\(j+2\) 阶初始位置同样乘 \(2^{-(j+1)}\)，一阶位置相等，k 阶正阶位置乘 \(2^{-(k-1)}\)。真实慢缺口 \(\mu^{-2}(g'-H_A-\gamma(u))\circ\Phi_s\) 的 j 阶系数为 \(2^{-j}\)。\(A\tau\) 和预定终端 \(\mu\) 保持原值。于是开半径 2 的球上有数值界，仍须办理实际各图、物料和缓冲的光滑/包含关系。以上两路仅覆盖明确生产的初始字段，后续 H6 的实际旧模型和列仍按其本身假设。

## 原 H6 仍待交付的确切量词

一种充分的统一形式为：固定有限模型和 C 后，**存在**有限原宽上界、共同 gap 及允许的强度区间，**对所有**随后合格的比率和 A、H2 所选真实 u，**存在** \(r_*(u,A,t,C)>0\)，**对所有** \(0<r_0\le r_*\)，同一逐步定义的 \(F_i^{(r_0)}\) 全部满足上述原始输入、H6 和签名表识别。若 H2 与后续选择联合构造，最低只需存在一个同时实现 H2 和上述实际家族估计的同一 u。单独的 H2 定理有存在量词，不能据此将任意 H2 见证代入后续。按阶段使用 \(J+6(m-i)\) 等足量阶数并扣除实际消耗。前价仅要对满足紧类/小增量条件的家族成立。具体数值阈值 \(r_*\) 可以等到 u 后求，原始价及决定终端宽比的上界须在比率前可用。

尤其可先给与 u 无关的上界 \(Q_C+1\)，再证明实际 \(Q^{(r_0)}\le Q_C+E(u,A,t,r_0)\) 且对固定 u,A,t 有 \(E\to0\)，最后取 \(E\le1\)。初始慢误差的典型量是 \(s^k\|D^k(g'-H_A-\gamma(u))\|/\mu^2\ (k\ge1)\)、\(s^{k+1}\|D^{k+2}u\|/\mu\ (k\ge0)\)。未带正次绝对尺度的旧角导或真实转动成本必须在家族上先有界。若只证明“对各 \(r_0\) 存在 \(Q(r_0)\)”再以它决定已选的比率或反过来选择 \(r_0\)，量词不足。H6 对实际普通/脉冲更新的归纳、同缓冲区的 transported/signed 表和预算认证，属于原 Installation 的接线工作。这里定位的是现有输入接口与其实际生产者之间的缺口。
