# 一阶整数载频界和同一图内两点的变化量

## N02 复查

固定 Mathlib 的 ContDiff/Operations.lean 418 的 iteratedFDeriv_fun_sum_apply 有隐参数 {n : ℕ}、{u : Finset ι}、{f : ι → E → F}。显式的唯一参数按 j、j∈u 接收 ContDiffAt ℝ n (f j) x。N02 的 hterm 正好取 u=m.support、n=k+1、f j=(fun y => b j • φ j y)；有限阶从自然数显式先算 k+1 再转 WithTop ℕ∞，与 n 的一次强制转换相同。结论是函数内的和，与第103行目标相同。若 elaborator 对函数元变量推断不足，可以在那一次局部调用显式提供 (f := fun l y => b l • φ l y) (n := k+1)；目前没有证据需要改动。

Complex.Basic.lean 277、317 处 ofRealLI、ofRealCLM 的函数强制转换均定义性地等于实数到复数的嵌入；后者定义为前者的 toContinuousLinearMap。κ/a/u/S 是局部 let，hS_eq 是整函数等式，因而可在 fderiv 的参数内部改写。第一次 change 不需要把 S 的系数归一化为 w*u；该归一化已有独立有限和证明。逐条遍历三重 public import 后确认 FTaylorSeries、ContDiff.Basic 和 Comp、FDeriv.Add、Complex.Basic 及复数有限和均可公开到达，MeanValue 亦可从 ExpDeriv 经 ContDiff.RCLike 到达。未发现除 horder 外新的确定 API 不符。此处为源码级分析，没有启动 Lean。

## 共同缓冲的精确输入

见 carrier-segment-interface.lean.txt。只要求同一观察图内 x 到 y 的整条直线段有同一组真实拉回相位，存活相位在每个段点为环境 C²，且真实 Hessian 的算子范数受 H 控制。实际图缓冲 U 只需覆盖 segment ℝ x y。如果 U 已知凸，x,y∈U 可用 Convex.segment_subset 自动提供包含。仅有两个端点属于一般开缓冲不足以控制段内的函数值；两个不连通小球上的常值梯度可分别不同。H 包括 χ 拉回引起的 Dφ·D²χ 项。所有 κ 值在同一向量空间上比较，物理卡之间的平行移动和任意曲线长度不属该接口。

## 实现所需的固定库出口

1. 对任意段点 z，将同一 m、φ、wavelength、w 代入 N02 的 k=1。由每个 w/w_l≤1、H 的逐项 Hessian 界和总绝对重数≤4，得到 ‖iteratedFDeriv ℝ 1 κ z‖≤4H。ContDiff/FTaylorSeries.lean 944 的 norm_iteratedFDeriv_one (f) 可直接改写为 ‖fderiv ℝ κ z‖≤4H。这项改写本身不附加可微假设。
2. 在同一点 z，C² 相位的有限线性组合是 C²；实到复的连续线性嵌入、乘 I 与 ContDiffAt.cexp（ExpDeriv.lean 190）给出实际 a 为 C²。fderiv_right（ContDiff/Comp.lean 724）将 Da 降一阶到 C¹。DifferentiableAt.inv（FDeriv/Mul.lean 771）由 exp 永不为零给出 a⁻¹ 可微，再用 const_mul 与 DifferentiableAt.smul（同文件84行）得 κ 可微。这个可微性输入必须有真实证明：Lean 在不可微点把 fderiv 取 0，一阶范数不等式本身不保证 Lipschitz。
3. Convex.norm_image_sub_le_of_norm_fderiv_le（MeanValue.lean 500）精确要求逐点 DifferentiableAt、段内 ‖fderiv‖≤C、集凸以及两个端点属于集。取 f=κ、C=4H、s=segment ℝ x y；convex_segment、left_mem_segment、right_mem_segment 和 dist_eq_norm 给出头中的终点减起点及 dist y x。这个已有 API 完整支付均值步，毋须新均值定理。
4. 如原树输入是按出现位置给的实际产品，可重演 J6c 证明内部的全局有限积恒等式，把整个 a 改为 N02 的 a；也可在同一观察图逐段点提供真实的局部函数胚等式，先运输其导数再比较两端。J6c 的匿名 4H 结论没有导出可调用的函数等式。此项仅需消掉载频，外部包络与支撑另行保留。对原文 2896–2909 行，尚须有真实图内全段、同一抽样相位及其 Hessian 的一致界、距离量化为 O(d₁h⁻ν)，并把变化量代入真实 determinant 的 Lipschitz 界；仅此两点界不能提供这些几何数据。

此处给匿名无体候选供主控判断必要性。没有认领、登记或写证明体。
