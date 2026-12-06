# 同一物理谱比的归一化与角导数

固定 TeX 1952、1954、1956–57。记 a=Im T₁₂，d=Re det T>0。a 可正可负。B06 `signed_gram_roots_eq` 和 `signed_gram_ratio_identity` 将同一正定二列 Gram 的真实正负谱值 p,m 的 p/|m| 与有符号 Gram 根、原文读数联系起来。对持续物理二列，`weightedPhysicalPair_ratio_germ` 所需的逐邻域图对称、二列插值和半正定权重给出实际谱比和模型平面谱比的 germ 及导数相等。

**精确归一化。** 令 u=2a/√d，R(u)=B06.spectralRatio u 4。公开的 `spectralRatio_eq_square`（SpectralRatio.lean 76）给出 R(u)=((u+√(u²+4))/2)²，且 spectralRatio a d=((a+√(a²+d))/√d)²。由于 d>0，两侧非负且平方相同，√(u²+4)=2√(a²+d)/√d，故两个谱比相等。公开的 `spectralRatio_identity`（117）给同一式的等价读数 √R−1/√R=u。T8-E OrientedPhysicalGram.lean 30 的 `spectralRatio_real_scale` 在 δ=2/√d>0 时也正好给此式，但它是私有声明。公开的 `phaseRowGram_real_change_signed_ratio`（70）针对给定非奇异实二列换基及两组真物理矩阵；反向时最终谱比变成倒数。归一化本身不需要引入这种几何换基。

**变参数。** 固定横向 y，若 a(t),d(t) 在环境实线上于 t 可微且 d(t)>0，由 d 连续得邻域内 d>0，所以上面的恒等式也是该处的 germ。由 `HasDerivAt.sqrt`、常数倍、`HasDerivAt.div`、`comp` 及相等 germ 的导数传递可得
u′=(2d a′−a d′)/(d√d)，(R∘u)′=2R(u)u′/√(u²+4)=R(u)(2d a′−a d′)/(d√(a²+d))。
这个 a=0 的特例正是 B06 `hasDerivAt_spectralRatio_at_zero_cross`（129），允许 d′ 任意。取 a(t)=1+t、d(t)=(1+t)²，于 [0,1] 有 a′=1、1≤d≤4、u恒等2，此例只否定整个窗口用 a′ 地板替代 u′ 地板的推断，未触及论文明确的真零交叉。TeX 1952 的真中心有 a=0 且 a′≠0，故 u′=2a′/√d≠0；C¹ 正则使局部地板在小开邻域持续。B06 QuadraticRatioBracket.lean 85 的 affine crossing 出口允许 d 随时间变化，由中心延拓得到真谱比地板。若全盒上实际有 |a|≤A、0<δ≤d≤D，和 |2d a′−a d′|≥γ>0，可取 C2 的 U=2A/√δ 与 α=γ/(D√D)。C2 为匿名检查，其中单变量导数证明未导出公名。

**现成物理窗。** B06 `exists_uniform_continued_physical_spectral_reserve`（PhysicalRootReserve.lean 18、48–65）在其明确 hX/hF、hmatch、hzero、hbase、him、hfloor、hcenter 等前提下，对闭参数球 × 同一 Icc 的每个点给真带权谱比 actual 的环境角导数 > μ₀/2，真平面 Gram 正定、两侧谱值及统一幅度界也在这个窗内。若物理抽样已落实为该窗的同一产品坐标并给到所需可测代表，直接调用 N01，使用原地板 μ₀/2。C2 的归一化估计适用于给定 u′ 地板的另外一类输入。固定物理比与规范比只在抽样盒上逐点相等时，`ae_restrict_mem` 加 `Measure.map_congr` 已足以运输此盒上的推前律；导数改写仍须环境 germ，包括区间端点。原物理构造仍须落实选窗/同一角坐标、实际源律和可测代表、密度与横截质量，以及多个所需图同时满足的储备。

**固定源核对。** 基线 d168aac74c00c613596481203a011b8d9bff09c8 的 recon/tree.json 与本地文件逐一 Git-blob 相同。PhysicalRootWindow.lean `568a984ac508c0d95960538fa9a5b163032253f4` 第27行声明、第65行真角导数，给选定 Icc 与附近 p。PhysicalRootReserve.lean `ebb2d28ebc2c2751a01019c4954f1ab5f8ec75d1` 第18行声明、第48–50行闭球和闭区间、第56行地板、第62–64行真实谱值、同一比值与上下界。SpectralRatio.lean `3b50d716d522684150ce03b75f94220609168e6b` 第76、117、129行。GramEigenvaluePair.lean `8fc59620f870a7b902f93f64cd2b4fae77cfaaaa` 第55、79行。PhysicalPairSpectrum.lean `f428d9aa46836c32ad9dba75f805fe0ea62f7e73` 第63行。QuadraticRatioBracket.lean `cbf5823163e987b9ec3fc940c276271f23bfb845` 第85行。所述物理出口是既有源码公开定理；此次仅核源码与数学，未对这些应用或 C2 执行原生验收。
