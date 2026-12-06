# 从实际两列的一阶数据计算纵向谱比导数

固定 TeX 1952–1957、2396–2414、2428–2441、2846–2851。已核 ff8092bc 下沿用的 B06 源 blob：PhysicalGram.lean 3edb960d764b1677df311a55251b1e2071cb6867，GramSpectrum.lean d5b50c454dd4be3ed2546e8b99b10eeee39aaa00，GramEigenvaluePair.lean 8fc59620f870a7b902f93f64cd2b4fae77cfaaaa，PhysicalSpectralSmooth.lean 667eeb5429d1da29aaf8067f8e5b5c650920c230，SpectralRatio.lean 3b50d716d522684150ce03b75f94220609168e6b。此为预审笔记，未认领、未形式化或编译。

**输入和实际对象。** 设 [Fintype ι] [DecidableEq ι]，X,F:ℝ→Matrix ι (Fin 2) ℂ，H:ℝ→Matrix ι ι ℂ。在选定 t，只需分别对每个行指标 r 和两列 j 给 HasDerivAt (fun s ↦ X s r j) (X₁ r j) t 与 F 的同型断言。源变量是实数，X,F 无需在 t 邻域处处可微。对最终操作子的实际两列 Z(s)=sqrtWeightedColumns (phaseImaginaryWeight(H s)) (X s)，输入一个 𝓝 t 中的图数据芽：Hᵀ=H、HX=F、phaseImaginaryWeight H 半正定，并给中心 d=Re det(phaseRowGram (X t) (F t))>0。由 B06 `sqrtWeightedColumns_gram_eq_phaseRowGram`（PhysicalGram.lean 77）得二列自身的 ZᴴZ 与 T(s)=phaseRowGram(X(s),F(s)) 在该芽上逐点相同。若消费者已经持有同一 ZᴴZ=T 的芽，可直接使用它。无需对 H 或其 CFC 平方根求导。若只取一个观测点处两 Gram 相等，一般不能搬移导数。

**一阶计算。** 固定 s=t，省略矩阵的 t 求值。B06 定义 T=(2i)⁻¹(XᴴF−FᴴX)。实参数下共轭和导数可交换。于是
```text
D = T′ = (2i)⁻¹ [ X₁ᴴ F + Xᴴ F₁ − F₁ᴴ X − Fᴴ X₁ ]
      = phaseRowGram X₁ F + phaseRowGram X F₁.
b = Im T₀₁,  b′ = Im D₀₁,
d = Re det T,
d′ = Re(D₀₀ T₁₁ + T₀₀ D₁₁ − D₀₁ T₁₀ − T₀₁ D₁₀).
```
(2i)⁻¹ 是 −i/2；X,F 是原位置与协向量表。如果输入本身已是加权的 Z,Z₁，那么 (ZᴴZ)′=Z₁ᴴZ+ZᴴZ₁，表达式没有 (2i)⁻¹。取反的非对角元 Im T₁₀ 会互换正负标签的比值方向。取 s₀=√(b²+d)，则 s₀>|b|。公开 `spectralRatio_eq_square` 给 R=(b+s₀)²/d>0。由真实条目导数得到 d 在 t 连续，因此此表示保持在 t 邻域。对平方商求导：
```text
R′/R = 2[b′+(2bb′+d′)/(2s₀)]/(b+s₀) − d′/d
     = 2b′/s₀ + d′[(s₀−b)/(s₀d) − 1/d]
     = (2db′−bd′)/(d s₀).
```
这里用 (s₀−b)(s₀+b)=d，未使用 log 的可微性。它给同一实际商的 HasDerivAt，零交叉还原已有 `hasDerivAt_spectralRatio_at_zero_cross`（SpectralRatio.lean 129）的 2b′/√d。B06 `gramDet_pos_iff_posDef`、`signed_gram_eigenvalues` 在正定窗口识别这两个显式根是该实际 Z 的两侧谱值；如外部给命名分支 p,m，则需其符号及谱成员在邻域内成立，才能由 `signed_gram_roots_eq` 运输 p/|m| 的导数。

**可核的最小接口与复用。** 一条纵向 HasDerivAt 足够。若想同时让调用者读取 Gram 和行列式的真正一阶导数，可把三个输出同时列出：每个 i,j 的 HasDerivAt ((ZᴴZ)ᵢⱼ) (D i j) t、HasDerivAt (fun s ↦ gramDet (Z s)) d′ t，以及 HasDerivAt (fun s ↦ spectralRatio (gramCross (Z s)) (gramDet (Z s))) [R(2db′−bd′)/(d√(b²+d))] t；其中矩阵值的乘法和取值均沿真实 s。若最终接口只取最后一项，前两个量是内部计算，一般不产生新的公共公理或结构。固定 Mathlib `HasFDerivAt.comp_hasDerivAt` 与 ℝ-线性的 Complex.conjCLE、reCLM、imCLM，`HasDerivAt.fun_sum`、乘法及 `Matrix.det_fin_two` 足够。B06 PhysicalSpectralSmooth.lean 46 给任意阶光滑性；GramEigenvaluePair.lean 90 的真实分支一阶公式要求 b=0 且外供 Gram 的两个导数。T8-E 是实框变换下的点态符号结论。对原 owner 的注册范围、最新 main 及 Issue 全量冲突，仍以复用角色与根的独立比对为准。

**怎样给 N01 地板。** 在同一抽样闭盒与同一纵变量每点计算 J=2db′−bd′，并给 |J|≥γ>0，R≥r>0，0<d≤D_max，|b|≤B。D_max>0。则真实 |∂R|≥rγ/[D_max √(B²+D_max)]。若已有 H31 的同一实际角变量和全窗地板可直接用 N01。反之必须识别物理切方向和同一源律，且所有常数在固定菜单上不随 h 漂移；逐标签点值或中心的一个非零 J 还需相应 C¹ 持续性、内缓冲及共同有限菜单。没有从 d>0 或 b′≠0 自动推出全窗非零。

**符号与非零条件的物理样例。** 在 ℂ² 取 H=iI，F=iX，则 Im H=I、Z=X、T=XᴴX。
- 取 X=(1+t)·[[1,i],[0,1]]，0≤t≤1。b=(1+t)²，d=(1+t)⁴，b′≥2 而 J=0、R恒等 (1+√2)²。真实图与真正定均满足，说明不能把 b′ 的地板代替 J 的地板。
- 取 X=[[1,i],[0,1+t]]，在 t=0 有 b=1、b′=0、d=1、d′=2。故 R′=−√2 R，而 R=(1+√2)²；漏掉 d′ 或拿错非对角元都会破坏此检查。

已逐字复核复用角色的 1215 B 匿名头 `notes/reuse/column-jet-spectral-ratio-interface.lean.txt`，Git 4d86cf028e96834cd5cced796953f3d890177219，SHA-256 4fdf1c833581bf8520fec82c9de8da7a96266670885b861fd21fb98c20168291，末尾有 LF。该头只承诺上述第三项。hphase 是环境邻域等式，终点函数逐 s 取真实 Z 的读数，数值导数以位置/协向量首 jet 表示。B06 PhysicalGram→GramTransport→GramEigenvaluePair 已带入 SpectralRatio，额外 Deriv.Star 第 45 行 `HasDerivAt.star` 直接处理实源共轭。数学与源级静审通过。

**最终头进口复核。** 定稿 1171 B，Git baef2f72ed9e0bf61c02b2f45846cf02fe38ccab，SHA-256 2f33d2ded99536b3fc20bc2cb6bad1580a83917e4774a06ae23f22c551bc2abc。将 44 B 的 `import Mathlib.Analysis.Calculus.Deriv.Star` 行连同 LF 原位补回即重现上述 1215 B 和原 Git/SHA。数学 type、图芽、实际终点与末 LF 均原字。B06 PhysicalGram→GramTransport→GramEigenvaluePair 导入 GramSpectrum 的 Complex.Basic 和 SpectralRatio 的标量导数库；真实参数下改用 `Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`，与 reCLM、imCLM 相同的实线性复合法，故无需另行使用 `HasDerivAt.star`。此为定稿源级静审票。
