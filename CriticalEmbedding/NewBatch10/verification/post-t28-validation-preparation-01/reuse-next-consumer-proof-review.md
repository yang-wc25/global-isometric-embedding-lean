# 固定旗标的 Morse 检验与实多项式见证复核

核对对象为 `reuse-next-consumer-audit.md`。结论为固定数值旗标的 T26 路线成立，建议把第 8 行的实际族等式和第 9 行的选取顺序写明。所用项目源码基准为 `1386d056809d1f390d24b2d00ac59dae75a11b69`。这次复核只读源码。

**同一参数和同一张图。** 固定参数化、旗标向量的一个数值代表、材料图及开域。记原各槽为 \(u_i(a,y)\)，投影 \(T_w((v_i,L_i)_i)=\sum_i w_i L_i\)。原几何需辨认旗标势在该联合开域上的公式 \(f(a,y)=b(y)+\sum_i w_i u_i(a,y)\)，或在每个考察点给出同一公式的联合邻域芽。于是固定材料点 \(x\) 后，在参数邻域内有 \(G(a',x)=Db(x)+T_w(J_x(a'))\)。这才给出 \(D_aG=T_w\circ D_aJ_x\)。`surjective_fderiv_globalAtlasChartJets` 的证明对所有参数给出了同一线性读数，`contDiffOn_globalAtlasChartJets` 给出其可微性。对指定 \(\ell\) 取某个自由槽的 jet 为 \((0,w_i^{-1}\ell)\)，其余为零。沿参数包含 \(h\mapsto(h,0)\) 的链律即得总导数满射。每点可另选实现方向；所有点仍用同一参数空间与一次固定的基。直接在该基定义的体积坐标上实施 T26 即可；若另指定原参数 Haar 测度，须用同一线性同构的推前与 Haar 比例转移零测。T26 只在联合开域内的坏零点索要总导数满射。当 \(G=0\) 时，等维切片 Hessian 满射等价于非退化。

数值 \(w\) 在命名旗标及数值选举后固定。任一非零代表均可；见证槽只需在当次计算点可用，不需给所有旗标同一槽或统一下界。单有参数点的权值非零不能替代上述芽公式。例如 \(u=a_0+a_1y\) 的参数一阶 jet 满射；在 \(a_1>0\) 上取参数依赖权 \(1/a_1\) 和背景 \(-y\)，所得旗标势 \(a_0/a_1\) 处处材料临界且退化。此例违反论文的固定数值权前提。独立的 `fixedFlagReading_realizes_twoJet` 是给定 bump 平台上存在实现指定二阶 jet 的系数；用它证明某另给参数族处处为参数次浸没仍需该族与这些变化的辨认。[GlobalJetAtlasChartRank.lean 行17–60；GlobalJetAtlasCharts.lean 行51–86；FlagSecondJets.lean 行137起；EqualDimRegularZeros.lean 行10–23；固定 TeX 行354、388。]

**选取顺序。** 对每一预选布局先验证其联合好事件为满测，旧参数空间、测度与旗标、覆盖图的索引预先固定。有限旗标和覆盖材料的可数图可在旧空间用 `ae_all_iff` 取交。若补充参数维数随布局变，用 `aeDependentMenuSections` 先分别取切片，再在同一旧空间取可数交。正测可行窗口中选一个好的旧参数，观察其真实临界位置，选适配的布局，最后才在该布局的好切片及正测可行窗口选补充参数。`existsCommonOldForDependentMenus` 给这个顺序，几何负责人仍须给适配布局存在及联合满测输入。Morse 性本身不排除不同旗标共用临界点；论文另用 short uniqueness。紧流形上孤立的全局闭临界集有限，单一开图上的离散集不能直接推出有限。[DependentCommonElection.lean 行16–45；固定 TeX 行388、636。]

**多项式。** 有限个固定非零实多项式的乘积非零，`MvPolynomial.funext_set` 对每坐标非空开区间中的无限有理值集可给一个共同避零的有理点。该点不自动满足其他任意满测事件；例如实轴的无理数集满测而不含有理点。有限维参数的 Borel/Haar 场景中，实际多项式求值解析且连续可测，`exists_compact_analytic_sublevel_bound_on_preconnected` 给每一紧球的小阈值上界，常数与阈值可依赖球和多项式；令正阈值趋零后，可数球穷竭给整个固定零集零测。此结论容许对可数个固定零集取并，但不购买移动见证的投影余维、独立平方项的维数费用或一个满足可数条件的有理点。零维参数的非零常数可直接处理。[Mathlib MvPolynomial/Funext.lean 行57、Analysis/Analytic/Polynomial.lean 行88；AnalyticSublevel.lean 行74；固定 TeX 行1272。]
