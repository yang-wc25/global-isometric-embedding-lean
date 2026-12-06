# Theorem 1 的全局极限、分支分离与量词

固定论文 60a95780c6dbbfca98a43b67b6837965cf17ff1d，TeX c823daa54a9eac94ac2c2fc5926082c84ab415ab。比较 ff8092bc7c110148c670df412abf8a82831fc7c7 发布后的树记录。Endpoint、Reference、Convergence、Foundations 子树仍依次为 f15b865f、873b8579、cb92b5b6、a296bfa3；本审所读 12 份关键 Lean 源逐一匹配固定树 blob。没有运行 Lean。

## 终点的精确命题

TeX 21–27、3719–3720 的顺序是 ∃绝对 n₀，∀n≥n₀，∀闭光滑 n 维 M，∀光滑正定 g，∃一个 F:M→ℝ^{n(n+1)/2}。Foundations/Target.lean 的 `PrescribedMetricTarget`、`PrescribedMetricAt`（Git ed0881b479ad…）按此顺序对每个 universe 编码；光滑、拓扑嵌入、各点微分单射和诱导度量等于原始 g 四项均用同一个 F。源类有紧、Hausdorff、欧氏图、无边界，未加连通性、可定向性或可平行化性。默认 CriticalEmbedding.lean 只导入这个命题定义。`Endpoint.arithmeticOnTail`（UniformThreshold.lean 249–273）在事先给定绝对费用常数 C 后，用同一个 arithmeticThreshold C 控制一组数值不等式。把具体秩、模板和损失适配为这样的绝对 C 是其上游义务。s、μ、源图数和无穷多导数阶在固定 n、M、g 之后出现，不能拿这些量反定 n₀。

## 按 h 选参数如何给出同一条历史

1. TeX 217–237 先固定缩放的分离高度 δ_b b；3333–3348、3457–3470 在参考图最后实现前，按既定低阶类、分离高度余量和头两阶操作选 ρ、初始门限和 0<h₀≤min(1/2,t₀)。要得到一张实际参考图同时实现初始误差和这些条件，对每个精度分别存在随精度改变且没有统一余量的参考图不够。参考图一旦实现，s、μ、有限物理图册和 F_* 在全序列固定（3295–3329）。随后各有限阶可用同一个已实现参考图的有限高范数，常数可以依阶而异。
2. TeX 3266–3289、3352–3375 要求：对于任一已达到的合法状态、当前给定阶及小 h，存在一次有限参数选择，产生同一个真实全局位移 V，同时有位置/速度估计和完整对称张量剩余估计。比较图用的是平滑位置，安装点用原位置。3520–3529 的精确转移含 `−2G(d(W−S W),dV)`，所以已有误差与先前各步对同一个 W 记账。参数无需随离散步数连续选择，也无需所有步共用同一次抽样；需要的是下一步能接在已取前缀后。若只给各 h 的互不相关近似映射，或者各图上的局部等距解，就不能调用该递推。乘分割函数粘局部等距解会出现 dχ·F 及交叉 Gram 项。
3. 3500–3516、3563–3587 使一个操作保住当前阶的标准化状态和 h_next=h^(65/32)。3591–3634 的 C_start 允许依赖本块入口的有限高范数，但对同一入口的一切合法延长须有足以保证退出的界；t_next 由固定参考图和下一标准类预先定价，不得随尚未选定的退出状态临时变小。由 h→0 与正指数，3646–3660 三项退出试验可同时实现。每块至少一次，且在有限次后结束。`Convergence.exists_scheduled_history`（BlockSchedule.lean 149，7bfc1a74f1c1…）在每个可达前缀给 advance、每个合法块入口给 forced、出口给 next，产出单一 state、严格递增 entry 及与实际操作相符的分块。其 `forced_exit_of_high_estimates`（85）消费上述高阶估计。此处论证同一可接续历史；没有把 ∀阶∃一列 交换成 ∃一列∀阶。
4. TeX 3636–3645 每块全部位移的 C^{K_r} 费用至多 2^(−r−3)ρ，总和 ≤ρ/4。K_r 最终并持续大于每个预定 k。先前有限块的有限项都是光滑映射；后继块给 C^k 绝对可和。每个 k 的物理换算因子含固定 μs^(1−i)，可依 k,s 很大，但不随迭代步变化。共同缓冲上的各阶一致收敛及欧氏值完整性在每张图给同一 C⁰ 极限的所有阶导数，公共源上的全局位移确保重叠处已一致。于是 F∞=F₀+ΣUⱼ 为一个光滑全局映射。由物理 C¹ 收敛、hⱼ=h₀^((65/32)^j)→0 以及原始剩余 ≤Cμ²hⱼ，得到 γ(F∞)=g。正定性给 dF∞ 单射。3678–3686 的双和也绝对收敛：每阶用再高一阶位移的绝对和及双线性乘积估计即可。

## 高度为何确实保住全局单射

TeX 50–52、217–231、327–336、3688–3715 在每个连通分支上用原始高度与辅助内禀距离的弦长下界 c_b d(x,y)，在异分支间用距下界 d_b。对角附近的弦长估计需投到中心导数的像上并取足够小的坐标凸球，固定左逆避免积分时方向抵消，辅助度量在该球上与欧氏坐标距离有界比较。远离对角利用紧致性、原始高度单射及分支内在直径有界。流形局部道路连通，各分支既开又闭；紧性使其有限。两个不交紧高度像的距离为正，有限对可取最小值。单分支时异分支条件为空，可给任意正分离额度；空流形另有直接见证。

对同一投影高度的累计误差 e，分支内有 |e(x)−e(y)|≤L d(x,y)，由导数上界沿分段光滑曲线积分并取长度下确界，无须选定最短测地线。异分支用 2η，其中 η 为物理值误差的上界。L<c_b、2η<d_b 于是分别给 (c_b−L)d(x,y)>0 和 d_b−2η>0。跨分支时不将无穷的 Riemannian edist 转实数作为分离证据。高度投影的单射推出同一个 F∞ 单射，随后由紧源与 Hausdorff 欧氏靶得到拓扑嵌入。分支内论证用范数、内积、局部坐标和路径长度，不需定向；TeX 96–108、111–125、217–223 对初始法向指标还另用相对定向系统及模二配对，未假设 TM 全局有向。中间几何生产者仍须对目标中任意 M 提供真实数据。

检错例可同时检验“每步已等距嵌入”和“各阶可和”两项：对 n≥3，在同一靶 ℝ^{s_n} 取 M=Sⁿ⊔Sⁿ 各赋单位球面度量，以 (x,±1/(j+1),0) 表示两支。每个 Fⱼ 都是光滑等距嵌入，各阶增量绝对可和，极限却把两个分支重合。失败的恰是原高度投影的严格异分支余量。这不是论文反例，原文显式保留了该余量。

## 对照公共 API 与尚欠实例

- `Endpoint.exists_heightMargins_before_finite_installation`（ReferenceInstallationBridge.lean 30）、`exists_raw_reserves_for_correction`（SmallCorrectionFamily.lean 195）先固定高度与正 allowance，随后需要实际有限安装的终点就是纠正历史的 F 0。`heightMargins_of_perturbation`、`injective_of_projectedHeight`（HeightSeparation.lean 48）、`norm_sub_le_of_height_derivative`（PathHeight.lean 85）支付上述端点稳定性。`Phase1.finite_components`、`second_countable_source` 及 `Endpoint.exists_witness_of_isEmpty`（InterfaceChecks.lean 53）覆盖相应源边界情形。
- `Endpoint.scheduled_embedding_of_chart_residuals_and_budgets`（ScheduledNativeSeries.lean 34，9706e3914b57…）的结论逐项关于同一显式无穷和。主要输入包括同一 state/move、每点固定 chart 内盒上的全阶控制、同一实际 Fⱼ 的 `FixedChartResidualBounds` 以及真实位移导数和位置的总预算。`Endpoint.sameMap_conclusion`（InterfaceChecks.lean 37）只在已有光滑性、单射及度量等式后给四项终点。
- 根 dag.json 的 frozen=false，L01–L05、E01–E03 仍列 unverified；E01 依赖 G01/P02/L05/F05，E02 依赖 E01。这些状态与条件式 API 并存。就末段而言，须继续付的是从同一已安装参考图及每个已达真实状态产出符合完整剩余、位置预算与指定高阶界的同一步，再以实际数值上界满足上述公共 API。N01 的边缘密度和 N02 的归一化相位微分只是这项有限操作中的输入。末段从这些前提到光滑等距嵌入的数学推论没有发现矛盾；它还没有给出无条件 Target 的 Lean 证明。
