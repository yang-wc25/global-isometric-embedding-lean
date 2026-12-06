# Q02.03 单个谱比读数的物理输入

适用范围为固定论文 `60a95780c6dbbfca98a43b67b6837965cf17ff1d`，TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`。N01 及匿名加权收缩例已由实际 `lake build CriticalEmbedding.ThirdBatch10.Checks` 验收，首轮退出码 0，共 2,838 jobs。该次 N01 公理输出只有 `propext`、`Classical.choice`、`Quot.sound`。本说明识别的是本次编译之后仍须提供的实际物理输入。

## 一张图、一个读数和一份原始测度

固定一次比较图、一个材料位置和一个抽样标签。把从宽角径坐标到实际波数据的局部映射记为 χ，把该实际数据上的谱比记为 R=λ₊/|λ₋|。积分中真正的标量是 f=R∘χ。TeX 2390–2414 用同一 Schur 主元和相容根获得实际弱对及其谱比；1956–1957 给出带正虚部 Hessian、两实际特征值与谱比的关系。2428–2441 在这个标量的物理窗口内选取保留正下界的横截坐标及移动中心。物理窗口的局部模型、图本身和原始测度都是这一步的输入。

在该宽图中取线性分解 (y,t)，t 为已选横截方向，剩余坐标均置于 y 中。归一化源的坐标记为 (u,v)，所属可测盒为 B×I。令 a=r_S h^σ>0，定义 Tₐ(u,v)=(b+a u,s+a v)。这里 a 是角径采样收缩率，与 2801 行网格间距中的指数 δ 不同。单个标签、一次材料比较中的 b,s 固定。设 σ₀=(μ×Leb)|_{B×I}，w 是归一化源坐标下的抽样密度，w≤D 几乎处处。要喂给匿名消费者的同一条实线 law 为

```text
(f ∘ Tₐ)₍*₎(w σ₀).
```

只要在 Tₐ(B×I) 上已建立 |∂ₜ f|≥c>0，沿 v 的真实导数就是 a∂ₜ f。N01 和 B07 有界密度定理给该 law 对 Lebesgue 测度的支配常数 D μ(B)/(a c)。在固定传输深度及菜单下，这一常数等于 [D μ(B)/(r_S c)]h^(−σ)。源的光滑性可用于取得 D；匿名消费者只需要归一化测度的实际几乎处处上界。它不会消去 D 或 μ(B)，也没有使用第三批 #8 的正有限盒归一化。

## 接入时须交付的具体事实

| 输入 | 可直接复用的源 | 仍须由实际标签/物理图提供 |
|---|---|---|
| 同一谱比与比较数据 | B06 模块 `PhysicalRootWindow` 中的 `CriticalEmbedding.NewBatch06.exists_uniform_continued_physical_ratio_bracket`；在其假设下得到具体 `actual(p,s)=spectralRatio(gramCross(Z(p,s)))(gramDet(Z(p,s)))`、在同一 `Icc L R` 上的有符号下界 μ₀/2 及光滑性。其 `U,V,H,Z` 来自同一次相容根延拓。 | 对抽样使用的 χ，证明宽坐标中的 f 与这个 actual 在支撑附近是同一函数（或同一沿 t 的芽）；将 material、其余角和半径送入对应的 p。所有除横截坐标外的变量须在切片求导时固定。中心处的点值或两个端点的夹逼不足以提供整个切片的导数关系。 |
| 正确的方向及矩形窗口 | B07 `Sublevel.exists_direction_coordinates` 由实际非零方向 d 给 e:E≃L(Y×ℝ)，且 e.symm(y,t)=y+t d；`coordinate_section_shift` 与 `coordinate_affine_line_jet` 保留沿 d 的同一条直线。B06 `eventually_partial_deriv_gt_half` 和 `eventually_uniform_partial_deriv_gt_on_compact` 在给定的真实纵变量上保留已得的导数下界。 | 在实际宽图中选择有效的固定 d 和 c，并证明包含归一化支撑的盒在 Tₐ 后留在此下界的缓冲区内。N01 需要对每个 y 的整个连通 I 成立；把断开的支撑外密度置零并不能提供中间间隙的导数下界。如果需有限个小盒，应在同一源上限制或拆分，再相加。 |
| 局部读数的可测代表 | 固定 Mathlib `ContinuousOn.measurable_piecewise`、`Filter.EventuallyEq.deriv_eq`、`Measure.map_congr`。 | 可测横截集与开时区间 J 上保留原读数，区间外取零；采样闭区间必须紧含在 J 中。于是切片导数及受限 law 的积分值都来自原函数。已经全域可测时直接使用原函数。 |
| 归一化抽样 law 与同一坐标中的密度 | B07 `map_withDensity_le_of_map_le_smul` 直接消费 N01 和 w≤D；`exists_coordinate_measure_factor` 在固定线性等价下给任意可测目标的同一正有限 Haar 因子。线性 e 满足 e(z+a u)=e(z)+a e(u)，故收缩与这种分解相容。 | 对论文 2808–2810、2824–2829 的具体 stratum，证明原始抽样就是上述 normalized law 在 Tₐ 及 χ 下的推前，且确有固定 D、可测支撑和横截体积上界。小球形 stratum 可由同一盒内的支撑密度表示；不能把任意被截去的子测度直接重新归一化为盒上的均匀分布。正 cubature 权重是在抽样之后选择，与抽样密度是不同数据。 |

B07 `map_restrict_withDensity_affine_le` 可在需要直接比较宽坐标的全维密度时复用。对于源维数 d_v，该法先给 a^(−d_v) 的全维因子；宽坐标中的横截体积在相应线性缩放下贡献 a^(d_v−1)。归一化变量上的链式法则一次得到相同的 a⁻¹，不用并行重复两个估计。若 χ 是非线性重参数化，χ 一般不会与 Tₐ 交换。此时应把 χ 留在 f 中并保留原归一化测度；若确实把测度转到另一张非线性图，应交付实际变化、缓冲域和其逆图/密度控制。B07 `exists_compact_inverse_chart_weighted_bound` 或 `exists_uniform_inverse_family_weighted_measure_bound` 适用于具有所需逆图数据的等维坐标变换。它们并不自行选定谱比方向。

## 对标签统一的量词

论文 2479–2504 先在紧的模型数据上选有限的菜单与共同缓冲，2741–2750 对给定深度 S 确定可用的角窗口，2801–2829 再从归一化源的有限类抽样。实际接线须展示 c 的共同正下界、D 与 μ(B) 的共同上界以及允许的 h 区间。它们可以随固定的 S、cubature 阶数 P、几何数据与菜单改变；要导出所需 h 次幂就不能令这些常数再依赖各次细化中的 h 或随 h 增长的网格标签数。材料导数的 b⁻ᵖ 价格是另一项输入；N01 只处理固定位置的标量 law。

已有通用拼接足以从上述输入产生单标签的边缘密度。本窗新声明的数学贡献止于 N01；匿名例验证了同一加权仿射收缩源的消费。下一项实质性几何工作是原 owner 识别具体的 χ、Tₐ 与归一化 law，并以同一已选窗口供给横截导数和统一常数。再声明一条假设这些事实的一般桥接定理不会减少该缺口，故此处只作复用交接。
