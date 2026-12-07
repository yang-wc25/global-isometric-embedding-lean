# H31 闭窗沿可测参数族使用 C5 缓冲的复核

H31（项目 Git 8e3ca2629cd3ee5de2ea1b461309b290dc1a91f9，第 82–99 行）在 K=closedBall(p₀,ρ)×[L,R] 的每点给同一个 A=actual 的环境 C∞ 和固定 p 的时间导数 >m/2，m>0。C5 候选头（c346d9dcdccecb129e07d5da8c3651aa11ca842b）要源盒每点的环境纵向芽和正导数地板。

1. 取 S={z | ContDiffAt ℝ 1 A z}，O=int S。固定 Mathlib 56a00585 的 ContDiff/Defs.lean:942,970,974,1035–1037（c589e5644a4a5d3317e398c306ec04bea45041fd）允许从 C∞ 降至 C¹，再因 1≠∞ 得 S∈𝓝 z。从而 K⊆O，A 在 O 的每点连续，限制 A|O 连续。此论证无须参数球紧，也不依赖 C∞ 层数的可数邻域交仍为邻域。
2. 给 P 其范数拓扑的 Borel 结构。BorelSpace/Basic.lean:188,395–406,658–660（a7ed6e2bc514a11e0020534b4fdcbbcaeee21481）的乘积实例只需一因子第二可数，ℝ 即可。Y 只须是可测空间；取可测 p:Y→P、s₀:Y→ℝ 及固定 a>0。Φ(y,t)=(p(y),s₀(y)+at) 联合可测。若源盒 B×[lo,hi] 的每点映入 K，则 W=Φ⁻¹O 可测，Φ 限制为 W→O 可测，与 A|O 复合得 (A∘Φ)|W 可测。对每个固定 y，t↦Φ(y,t) 连续，故 W 的纵向纤维开，源盒每点包括端点都有所需双侧时间芽。无需 Y 有拓扑、p 连续、Φ 联合连续或所有 y 共享统一的延拓宽度。
3. 写 s=s₀(y)+at。在每个源盒点，固定 p(y) 的时间函数环境可微，故链式法则给 (A∘Φ)′_t=a·∂₂A(p(y),s)>am/2。用 C5 的拟证结论可取地板 c=am/2，在同一 σ=(μ×volume)|源盒 下得 AEMeasurable (A∘Φ) σ 及 σ.map(A∘Φ)≤[μ(B)·(ofReal c)⁻¹]•volume。允许 lo=hi 或反向空窗，各点条件按实际盒量化。若目标是外部实际抽样 Q，再保留其源支配及 Q-AE 的读数身份。
4. 原始读数 A₀=ratio(Im T₀₁,Re det T)、T=phaseRowGram(U,V) 可单独处理。H31 的 U,V 环境 C∞，d=Re det T 在 K 为正，故 A₀ 在 K 每点环境可微且 C¹；可另取 O₀=int{A₀ 在该点 C¹}。对固定 p∈closedBall，H31 给 A₀(p,·)=A(p,·) 于整个 [L,R]。因 L<R，两端亦有 UniqueDiffWithinAt；用两个环境可微性将两侧的 deriv 换成 derivWithin，再由 EqOn 得相等。对应 TangentCone/Real.lean:100 和 Deriv/Basic.lean:471,628。仅在单点或仅几乎处处相等均不能照搬这步。该论证用非退化的 H31 窗，故也覆盖收缩后源窗只含一个点的情形。
5. 上述推前针对明给的 Φ 与 A。H31 本身没有认定 Φ 是原论文的角径抽样，也没有识别别的波的实际比例。原 P04/Installation 的正开口标记帧与 TB08 的实际源律衔接仍保其归属。此为条件式源码复核，C5 尚无原生验收；无新增声明、认领或编译。
