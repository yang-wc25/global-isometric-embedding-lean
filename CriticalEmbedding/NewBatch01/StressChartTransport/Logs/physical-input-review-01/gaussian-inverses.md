【新增 B01 只读衔接/续租｜真实 Gaussian 两行、有限主波递推与逐次逆损失】

接续7451611221、7451729622、7451825949。本条无新认领、无新公共名、无新增Lean正文；原#8/Q01–Q03、原#6/P04与B06/B10的节点归属保持。root及原三直属分别核对固定原稿、实际算子源码及小分母/重锚估计。以下数学衔接不计入已编译完成数；AH39四份完整候选仍未编译。

固定原稿：60a95780c6dbbfca98a43b67b6837965cf17ff1d，TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab。当前远程main 4c8d66c363acdd5bfb06424c4fd661c4126811a3。以下源码身份均按不可变blob核对，未把远程读取称作本地同步。

### 1. 同一个真实T₁的物理共轭

[原稿2643–2711](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2643)中必须保留同一冻结(z,ξ,H,B)、实际左右核和HXⱼ=fⱼ。先以Q=Im H>0作y=Q^(1/2)Y，X′=Q^(1/2)X、f′=Q^(-1/2)f、H′=Q^(-1/2)HQ^(-1/2)，故Im H′=I；相应常数Jacobian也须进入测度。m>0时Cₘ=(m/π)^(n/4)exp(imR[y,y]/2−m|y|²/2)。B列用HX=f消去零阶项，bar B列用H bar X−bar f=2i bar X，得到真实D_X A−D_X*D=g，D_X*=−D_bar X+2m bar X·y。

现有多项式creation是t−∂t，因此还需t=√(2m)y这一实伸缩；仅白化Q仍不足以接源码。物理D_X和D_X*各带同一个√(2m)。推前测度为(2π)^(-n/2)e^(−|t|²/2)dt。复酉变换在占据表示/creation上进行，不能直接把实物理坐标y换成复坐标。

gaussianPolynomial_curl_trace直接给D₂D₁*−D₁D₂*=im(tr Z+ΣᵢⱼZᵢⱼCⱼ∂ᵢ)，Z=2i(X₁bar X₂ᵗ−X₂bar X₁ᵗ)。B06 twoColumnOperator_apply逐项为同一Z。一次激发按列记矩阵是Zᵗ；其特征值仍为λ₊、λ₋及零。正规序的trace不可丢，故分母为im[(p+1)λ₊+(q+1)λ₋]，不是im[pλ₊+qλ₋]。

根已读回的实际复用：[GaussianPolynomialRows.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Correction/Phase1/GaussianPolynomialRows.lean) blob4058df96ab3e4c8165abd4ffb92abb117d2627b9（67–71、95、111）；[GramSpectrum.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/NewBatch06/GramSpectrum.lean) blobd5b50c454dd4be3ed2546e8b99b10eeee39aaa00（36）；[PhysicalSpectralRealization.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/NewBatch06/PhysicalSpectralRealization.lean) blob27a92bb5fb0425d21b72ba51e4698dbc29e7aa36（20）；[B10逐式交接](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/NewBatch10/HermiteSubstitutionHandoff.md) blob58ec0524051dcede6a0000579d6c159c85f54b09。上述已写证明源码不等于本窗新运行过其build。

### 2. 同一有限curl逆与实际两行解

[HermiteFiniteCurlInverse.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Correction/Phase1/HermiteFiniteCurlInverse.lean) bloba88d1488a00fd179342d809213e5d86b4440c802中62、85行给同一T_D→ₗ[ℂ]T_D逆及相容修正，前提仍是实际两列的literal hdiag及每个|α|≤D的移位特征值非零。B10的Wick等价、两个ladder规则、实际代换链式法则/次数保持可以直接复用；原#8须完成同一个T_U=Wσ_UW⁻¹同时交织两个方向的D、D*，并给变换后真实curl矩阵的hdiag。

对gⱼ次数≤D+1：curl≤D，求得D未知量次数≤D，修正g′ⱼ=gⱼ+D_Xⱼ*D仍≤D+1，兼容原函数A≤D+2。因此保持次数的是curl逆，不能把整个两行逆误记为次数不增。必须先解D并修正，再对纯导数系统作可逆行操作、占据旋转、取原函数；一般复行操作不会同时搬运原两行中的导数与共轭伴随系数。[OccupationPrimitive.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Correction/Phase1/OccupationPrimitive.lean) blobcfcdb2bcd3d272418977def9f196c30bec81a83b的gaussianOccupationPrimitive_spec（236）已保留√(2m)和共同真空，但需要上述实际两方向识别。

有限家族无需对选择的特征基求导：在固定复多项式系数基上建立真实两行L(z)逐点满射后取R(z)=L(z)†·(L(z)L(z)†)⁻¹，其中†表示伴随。实参数下复矩阵逆的光滑性可用固定Mathlib contDiffAt_ringInverse；原#8蓝图Q01.05p已登记该路线。固定缓冲上的满射/系数导数及共同正下界仍须实际输入，不能以无关实Hilbert接口代替。

### 3. 主波有限阶递推的次数、价格和选择顺序

[原稿2741–2782](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2741)：连续角向积分的主波只需在深度S对应的小开片上保住p+q≤3S−2的有限分母。全部整数的(A)另在实际抽样点施加。B06 [PhysicalRootDivisors.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/NewBatch06/PhysicalRootDivisors.lean) blob31ba501d3b7f47f601b3cc26c7ee5cb523daba9d保留同一物理窗口与命中时刻；无限Diophantine下界不能推广成整个开片每点的条件。

除去w和指数后，实际算子为iM_(z+dY)(ξ)+dM_(z+dY)(iHY+∂Y)+d²Γ̃_(z+dY)。连接项从P₂开始。r≥1时P_r最多升r次、价格b^(1−r)。第j≥1层的互补forcing次数≤3j−2、价格b^(1−j)；下一层左forcing次数≤3j−1、价格b^(−j)。curl减一次、有限逆保次数、creation和原函数各至多加一次，故deg Cⱼ≤3j、Cⱼ⊥=O(b^(1−j))、Cⱼ=O(b^(−j))。j=1的相容性来自实际HX=f和H对称；后继来自已经支付的上一层核方程。

中心导数b^(−k)是随中心移动的系数/包络坐标中的估计，不是对固定物理x的完整振荡波直接求导而不计相位。固定S的系数逆在小开片可光滑微分；角向导数只改有限常数。先取Sg₀>4，再选抽样小指数，晚选的矩、积分/截断阶只增加有限输入导数，不回头要求更大的主波占据cutoff。

### 4. 逐次求逆仅一份小分母价格的实际含义

[OccupationDivisionChecks.lean](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Correction/Phase1/OccupationDivisionChecks.lean) blob38b46fa873711af668ae2c8bd6147e3b68e3fa85的occupationDivision_weighted_square_sum（123）给输出可求和及K²倍输入平方和，K=(|m||λ₋|ε)⁻¹，并由输入多两个occupation grade支付分母的次数增长。curl先费半grade，修正creation再半grade，所以全两行解费三grade及一份ε⁻¹。ε=h^η时输出固定grade的h幂不会随grade增长。此结论不是plain L²有界逆。

Cₘ⁻¹乘物理Schwartz函数通常指数增长，应放在Gaussian加权空间。乘Cₘ是相应L²空间之间的等距变换；要到物理Schwartz仍需正交/完备性、物理→grade、grade→物理、截断完成四步。固定Mathlib可复用HilbertBasis.mkOfOrthogonalEqBot/Parseval、Schwartz导数和实线性换元，尚未找到直接给此Gaussian–chirp具体双向Fréchet识别的定理。原#8 [CONTINUATION2_PROOFS.md](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/4c8d66c363acdd5bfb06424c4fd661c4126811a3/CriticalEmbedding/Correction/Phase1/CONTINUATION2_PROOFS.md) blobc5a1f75e671df60f3c16bb281437645c41473bcc的161–167行也明确保留这些缺口。

纯逆冻结z,ξ,H,B,m，但φ(Y)=Π_(z+dY)T(Y)/2及实际Taylor余项不冻结。每步余项满足C_j h^(−η)(d/b)并消耗更高的有限输入seminorm；L步后gain为[h^(−η)d/b]^L。负m用完整正m解的复共轭。不能从中心/参数逆矩阵的高阶求导估计推断这一空间seminorm结论。

[混合逆2931–2966](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2931)使用同一真实κ=(w/i)a⁻¹da、M_x(κ)、Π和ℬ；代回真实位置后余项精确为2wa sym∇c₀。s阶逆微分中ℓ个被微分矩阵有ℓ+1个逆；按d^s加权后，保守coframe界给C_sΔ⁻¹[d/(bΔ)]^ℓ(d/b)^(s−ℓ)。严格支撑不等式使额外括号≤1，因而仅保留外面的Δ⁻¹。未加权导数本身可以有Δ^(−s−1)，不可删除。w/d=d，结合上述加权估计，残差每步gain至多C_j d/Δ；全局安全下界用h^(γ−2nβ−η)。零延拓在预先核验的较大可逆开buffer内利用forcing紧支撑，不新添依赖Δ的截止层。

先固定Lg₀>4，再取η+2nβ<g₀/4，纯/混合L步均有至少三次h增益。增加输出grade只增加有限输入grade和常数；h阈值在这些有限阶确定后缩小。对所有grade给同一个常数并非论文要求。

### 5. 取消叶与改变锚点

[原稿3137–3157](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L3137)已写中心分离储备。等宽时，⟨z−z′⟩_d≤C⟨x−z⟩_d⟨x−z′⟩_d；先从乘积两因子预留任意固定N个位置权，再取出与观察点无关的中心分离因子。pointwise混合逆保留该因子，固定锚点的纯线性逆也保留；随后用更高有限输入权换锚。只证明远处shell衰减不足以完成此步。

两宽度时不能要求所有粗叶相对细锚都按d₂快速衰减。权≤4的真实树分类排除了“存活旧叶加两片抵消新叶”（权至少5）；一个细叶加两片抵消旧叶的forcing仍在细锚附近，旧包络的d₂加权导数受d₁加权界控制；两细叶只有相同固定标签才成为纯返回，否则为中性或混合。慢全局normal不添相位叶。权5–8余项只需原有乘积估计，不新生粗纯逆。取消必须针对同标签的完整拉回相位（含chirp），不能用每张图独立线性拟合代替。

### 6. 状态与续租

现有蓝图Q01.04a–g、Q01.05a–h/p与B10代换交接已经覆盖这些义务；本窗不重复建立通用逆、Hermite、LLL或hJ包装节点。实际物理共轭、双行intertwiner、Schwartz识别及统一材料常数仍为开放producer，有限多项式支路可继续独立推进。未发现足以触发停止条件的不可修补反例。

远程main新B10 T22提交4c8d66c363acdd5bfb06424c4fd661c4126811a3：唯一父a672aa06，tree9769617b1b54ba97a44dbf869f059ae6111a3b23。root全文读回5/5新增40580B，完整blob树10889→10894，所有旧path/mode/SHA/size保持，零修改/删除；T22候选仍为.lean.txt。root于2026-12-06 05:03:45 UTC对同一原执行器实际pwd检查，仍在创建进程前HTTP502，未启动Lean/Lake/type/axiom查询。本条零新增编译证明，沿用AH38最后实际验证记录，绝不把源码中的#print axioms命令当作本轮执行输出。

继续原三直属，未开新团队/孙代理/分支/定时或自动唤醒。当前转向原Incidence的实际稀疏关系、短基本输入、带资格着色核心和保护复制接口，继续只读排重及数学复核；恢复后按原共享锁执行AH39冻结候选的原生核验。