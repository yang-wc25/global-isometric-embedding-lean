# J6d 同一载子沿受控线段的两点估计

独审通过 `notes/proof/carrier-segment-interface.lean.txt` 的一个匿名接口（957 B，Git `3d192345da4d8c007f3cb8593d4a6af44b017d72`，SHA-256 `f041068565f194c9545458ba96c45842400b392cd2a71bfdd7fef68769c6fda9`）。J6d 是点对消费者，J7 保留给既有的原生核验。这里只审无体头、数学和固定 mathlib 源码。

## 量词与实际可微性

固定实赋范空间 E、同一抽样、同一有限支撑 m、同一正数 w 和常波长族。给定 x、y 后，对线段上**每个** z 及**每个**存活标签，输入该观测模型中的相位在 z 的环境 C² 和真实二阶导数算子范数上界 H。`ContDiffAt` 控制段端点处的环境微分。无需在整个 E 统一 C²，亦无需有限维、完备、额外连通性或一个固定厚度的邻域。若实际缓冲区为 U，调用者须将整条线段包含于 U；U 凸且含两点即足够。两端点可重合。净支撑为空时指数恒为一，归一化导数恒为零。

取段内 z。支撑上有限和保持 C²，实到复连续线性嵌入、乘复常数及复指数保持实 C²，所以该头中的实际 a 为 C²。由 `ContDiffAt.fderiv_right_succ`（`ContDiff/Comp.lean:728`），z 处的实 Fréchet 导数场 Da 为 C¹。又由 `Complex.exp_ne_zero` 和 `DifferentiableAt.inv`，同一 a 的倒数可微。常数乘法和 `DifferentiableAt.smul` 给出实际 κ 在 z 可微。这里目标是带自然复标量作用的实连续线性映射空间。此步不能从 `‖fderiv ℝ κ z‖≤4H` 反推，因为 mathlib 在不可微点仍定义该项为零。固定版本的 `ContDiffAt.differentiableAt` 使用阶数非零这一前提，阶数 1、2 均满足。

## 常数、增量以及换图

在同一个 z 的同一个 a 上使用 N02 的 k=1。每个存活标签满足 \(0<w\le w_l\)，所以 \(0<w/w_l\le1\)。由 \(H\ge0\) 和净重数预算，

\[
 \|D\kappa(z)\|
 \le \sum_{l\in\operatorname{supp}m}|m_l|(w/w_l)\,\|D^2\phi_l(z)\|
 \le H\sum_{l\in\operatorname{supp}m}|m_l|\le4H.
\]

第一步的范数表示由 `norm_iteratedFDeriv_one`（`ContDiff/FTaylorSeries.lean:944`）对齐。对凸集 `segment ℝ x y` 用 `Convex.norm_image_sub_le_of_norm_fderiv_le`（`MeanValue.lean:500`），分别提供上一节的真可微性和本节的范数界。两端成员资格与 `dist_eq_norm` 给出头内方向完全一致的 \(\|\kappa(y)-\kappa(x)\|\le4H\,\mathrm{dist}(y,x)\)。

仅在两端有 Hessian 界不能代替段上界。实相位 \(\phi(t)=2t^3-t^4\) 在 0、1 的二阶导数均为零，一阶导数分别为 0、2。取一个净标签和单位波长，就得到端点版本的反例。若 \(\phi_l=\psi_l\circ\chi_l\)，须在同一观测模型中对 \(D^2\psi_l[D\chi_l,D\chi_l]+D\psi_l\circ D^2\chi_l\) 估计 H。原文应用仍负责提供含段的实际 chart buffer、同一次抽样和实际距离界，并把所得增量与低数据延续及行列式变化的误差合并。

## 对接范围

微图 S1–S5 的证明顺序足够。既有 J6b、J6c 得到单点 jet 范数；已读的这些源中均没有 J6d 头所述整段增量例证。J6c 的原叶产品与净指数的整函数恒等式是其匿名证明内部的局部事实。下游可重演该有限积等式，或在对应观测图中提供并运输同一载子的邻域等式。J6d 自身已使用净指数，可以直接消费公开 N02 和库均值定理。J6d 不需导入 J6c，也不增加公名。原文的实际换图、相位输入和 guard 转移由原认领维护。

已复读含此项更正的证明角色说明（4066 B，Git `0426d901d7ea0a0da515840ad8f7ebe9c42c26e9`，SHA-256 `d0ab17d0cc94c82367cbbda29a7b4c40e4e3477f45105b05ca1245cd48f163e0`）及 S1–S5 微图（3828 B，Git `a240276747d4a4e248dd318dab2dcde76ae5c6e5`，SHA-256 `fed8611276a7246eb0efc1862488f35fbd95f6d8c0f05b3d04faf66e9f64449f`）。此票可用于该匿名头的阶段一冻结。
