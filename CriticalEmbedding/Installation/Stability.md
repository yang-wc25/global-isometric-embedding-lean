# #7：原始度量的共同扰动窗口、实际全局脉冲与完整普通圈形状

这是 `Stages.md` 后的增量证明核查，不重写已有认领。基线为真实 main `7e54e3036b443a8f927c52ee6fd521ae9ee86bb1`，论文固定在 `60a95780c6dbbfca98a43b67b6837965cf17ff1d`。所有新内容仅在 `CriticalEmbedding/Installation/`；公共入口、Lake 和未冻结的公共 DAG 均未修改。

本批冻结 23 个 producer，62 条公开 theorem，另 19 项定义/缩写。`StabilityChecks.lean` 是第 24 个严格检查源，对 81 项公开声明逐一查询完整签名和公理闭包。`StabilityValidation.json` 列出精确名称、源码行、import、Git blob 和 SHA256。定义与证明分开计数；本批不声称 Theorem 1 已证明。

## 1. I04：独立给定的 g、原有限覆盖与同一 signed 更新

全局前置定位为固定 TeX 234–315，尤其 H1 的 257–274；安装依赖为 1971–1993、2034–2063。`H1FixedCoverTransport.exists_metric_normal_gap_radius` 从同一实际旧浸入 `P` 和独立给定的正定 `g` 取得紧致 Gram 下界 `β>0`，取 `a₀=√β`。此后任意真实 `Q` 满足

```text
‖dQ(v)−dP(v)‖ ≤ τ‖v‖g,   0≤τ≤a₀/6
```

即得到 `Q` 的微分单射和实际法向投影间隙 `≤3τ/a₀`。同一旧有限覆盖的每个法向列通过共同 ambient polar 搬到 `normalSpace Q x`，仍光滑、正交单位，逐点移动 `≤7τ/a₀`。`derivative_displacement_of_stage_bounds` 用实际各步微分差的部分和控制从原 `P₀` 到每个后来 `Pᵣ` 的差，所以可以直接从原列搬到任一部分阶段。

高阶列预算的量词不同：在真实 `Q` 固定后，紧的 maximal-chart 缓冲块给每个有限 `J` 的共同常数。仅小 C1 差不推出独立于 `Q` 的高阶常数。本批明确保留这个区别。

`H1PrimitiveTransport` 消去 `Q` 的小 C1 差输入。它从原幅度、相位和局部二架的实际紧致预算先选 `λ₀>0`；随后每个位置误差 `η>0` 决定一个共同频率下界 `L≥1`。对所有 `f≥L`、所有 `|λ|≤λ₀`，同一个真实

```lean
Q = P + Reference.primitiveCorrection f (fun x => λ*a x) φ e₀ e₁
```

满足所要求的 C0/C1 差，原覆盖同时有效。精确位置等式 `‖Q(x)−P(x)‖=|λa(x)|/f` 还检验在非零幅度处确实改变原图，而非复用旧图充当更新。

`H1SignedGramWindow` 用同一实际有限更新对幅值的二次依赖

```text
R(λ)=((λ²+λ)/2)R(1)+((λ²−λ)/2)R(−1)
```

证明 `|λ|≤1` 时系数绝对值之和为 `|λ|`。两端点各自的 H1 估计取同一个较大频率下界，得到整个 signed 区间的 Gram 估计。`bilinear_error_bound_from_units` 将单位槽估计提升到任意两个切向量，包括零向量。

`exists_signed_primitive_critical_graph` 的实际量词为

```text
原 g → 同一 b,δ,g′,cb,db → 后选实际水平浸入 P 与原有限覆盖
     → 实际 a,φ 与 C1 价格 p → λ₀ → η → L
     → 任意 f≥L 和 |λ|≤λ₀ → 同一 Q 与 F=initialCriticalGraph hn δ Q b。
```

这个 `F` 同时具有光滑性、闭嵌入性、微分单射、原 `g` 的原始高度裕量及全部新法向列。其原 `g` 残差与预期支付后的 `g′` 残差之差，在任意两槽上为 `≤|λ|η‖v‖g′‖w‖g′`。原高度距离使用 `g`，水平误差使用 `g′`，没有把两种度量混用。

`H1SignedBatch` 再先固定有限家族及 **topological supports 两两不交**，选择共同 `ρ₀>0`。后来每个槽可以独立选择 `fⱼ≥L`、`|λⱼ|≤ρ≤ρ₀`。同一实际有限和的 germ 在每点等于唯一活动槽或原 `P`，所以双槽误差为 `ρη‖v‖g′‖w‖g′`，没有槽数因子。消费者使用两处非零幅度、`L+1/L+2`、`(-ρ,ρ/2)`，另核验 `Fin 0` 空族。这里不声称对重叠支撑也能直接删除交叉项。

这四个源没有生产任意闭流形上的水平浸入，也没有生产完整 H1 迭代或 H2；它们对实际给定的同一个 `P` 完成所显示的构造。`n≥7` 仅是高度坐标库存，不是目标绝对阈值。

## 2. 普通圈：完整有限阶形状估计已经组装

定位 TeX 2146–2187 的普通圈 H6。前批已经给出径向 Hessian、旧切向泄漏和 polar 差，本批 `NativeShapeJetIdentity` 将同一新法向投影、同一 polar、真实旧 Hessian、真实 purchase 和余项写成完整四项恒等式；`NativeCircleProfilePrice` 生产新位移与其导数的实际有限阶价格。

`NativePhysicalShapeJets.exists_physical_shape_jets` 在固定 `J`、物理相位、紧缓冲、旧奇异值下界 `b>0` 和原始物理预算 `R` 后，先选 `K,δ>0`。随后允许后选 `L>0`、中心、新旧宽度 `0<s≤r`、`s≤1`、`Ls≤δ`、实际 `F,a,e,p`、旧拟合表 `M` 及旧误差。输出为完整向量值双线性 Hessian 的所有 `j≤J`：

```text
JetBudget J nativeScale O O
  (shapeError F Z c s L (M+purchase))
  (K*(eOld+s/r+L*s)).
```

输入是同一原始场的物理 `r` 加权导数：旧 `F` 到 `J+3` 阶、幅度/二列到 `J+2` 阶、相位到 `J+2` 阶，以及实际旧拟合误差。没有假设新 shapeError 的价格，也没有以零阶估计冒充 C^J。此组装使用 `L>0`，故 `μ=Ls≥0`；其他脉冲恒等式允许 signed `μ`，不能将范围混同。

`NativePhysicalShapePolar` 和 `NativeIntrinsicShapeJets` 从同一实际第一导数差取得投影间隙与真正 normal-fiber 等距，证明购入行确实属于旧法向纤维，并把误差的每个 `(v,w)` 识别为新 normalized normal Hessian减去旧表经过 `actualNormalPolarEquiv` 的像。纤维归属和 polar 证书由这些实际前提生产。

`NativeShapePhysicalization` 使用实际物理更新 `F(z)+(sμ)Z((z−c)/s)`，证明其重新居中的 native 图等于旧 native 图加 `μZ−μZ(0)`。从真实 maximal-chart germ 将同一结果接到全局映射的 `trueSecondForm`。一般流形的实际更新 germ仍须由相应拼接供应；不能只由局部公式宣称全局构造完成。

独立非线性实例取旧曲线 `(1+k(y))k(y)E`，其旧切向 Hessian在指定槽为 `2E`。真正圆更新后，该切向 Hessian的新法向投影对每个正宽度均非零；它检出误删旧切向泄漏的错误。另核验非空物理球、任意有限 `J`、非零和零频率以及真实全局欧氏图的二阶基本形式。

## 3. 同一脉冲公式在非等距图册中定义实际全局映射

定位 TeX 2057–2063、2331–2342。`PulseChartConsistency` 首先对任意可逆、允许非等距的坐标微分 `C` 证明：旧 `A` 和真实协向量 `ξ` 同时变为 `A∘C`、`ξ∘C` 时，实际 `dualTangentLift` 不变。然后从两个真实 maximal-atlas charts 取得转换微分及逆，证明两图的物理更新逐点相同。独立消费者使用 `x↦2x`，实际长度从 1 变 2，更新值仍相同。

`PulseGlobalRegularity.globalMap` 以 `chartAt` 定义一个唯一全局函数；`globalMap_in_chart` 证明它在全部 maximal charts中等于原物理公式，`globalMap_smooth` 从同一旧浸入 `F`、实际联合光滑 `K`、原始 `a,ψ` 和非零周期 `T` 证明全局 C∞。`U,H` 的光滑性由 literal integrals取得，不作为附加输入。没有选择全局法向单位，也没有加入非空、连通或可定向条件。

`globalMap_scale_identity` 用 `μ=1,-1` 的奇偶部分定义真实两项，再对所有 signed `μ` 证明同一个 `Gμ−F=μU+μ²W`。`PulseGlobalStability` 对固定的实际宽度 `r`，以原 `g` 的紧致估计给共同 C0/C1 价格；原高度 `cb,db` 的裕量保留为 `cb/2,db/2`，并从同一原 Gram 下界保持微分单射。因此同一个 `Gμ` 同时全局光滑、闭嵌入、浸入及具有原 `g` 的高度裕量。

这里的全局 `δ` **在固定 r 后选择**。独立消费者选择真实正弦剖面、`r=1/3` 和严格负的 `μ`，保留任意满足已列前提的同一原 `F,g,cb,db`，并在每张最大图恢复原公式。它是对实际更新接口的检验，不是从无输入构造任意闭流形的初始 `F`。

## 4. 原始材料数据的全角、有限阶统一预算

定位 TeX 2057–2063、2152–2187。`PeriodicJointJets.exists_compact_cylinder_bound` 对真正光滑、角周期的 `f:E×ℝ→W`，在固定紧材料类 `Q` 上先选一个常数，控制全部混合 joint tensors和全部角读数。证明以整数周期平移保持每个实际迭代导数，将读取点移入紧圆柱。`exists_actual_reading_bound` 此后才量化实际原始字段与相位，其输入只约束 raw tuple 的正阶 jets，不约束相位值。

`PulseProfileBudget` 的真实 raw 为 `(p,w,(wᵢvᵢ),a)`。它通过同一个 window acceleration的 literal积分构造 `(aL²K,H)`，证明联合光滑和周期性，并在数值球上给所有 joint jets的统一价格。零权处无需未加权 `vᵢ` 光滑；非零窗口消费者使用两个真实正交单位和权重 1，覆盖任意有限 `J`、任意相位偏移，另核验零权处完全不读取任意坏的弱向量。

`PeriodicNativeJets` 使用真实相位 `φ(c+s y)/s`。正阶导数具有精确的 `s^(j−1)` 因子，而材料字段拉回具有 `s^j`；当 `s≤r` 时，原始物理 `r` 加权 jet预算给同一 native 预算。`PulseNativeProfileJets` 将其直接代入实际 raw，生产同一个 `(aL²K,H)` 的 `JetBudget`，常数先于两个宽度、中心、所有后选字段和任意角偏移。

非线性消费者取 `φ(x)=x²+1`，核验基值为 `1/s` 而 native 一阶导数在指定点为 `2s`。真实非空物理窗口上的完整 pulse pair在所有 `0<s≤r`、所有 offset及所有 `j≤J` 共用一个常数。没有把 physical `d(φ/s)` 的 `1/s` 增长抹掉。

## 5. 完整脉冲 Hessian 与正确的 physical C1 宽度因子

`PulseJointHessian` 对真实联合场 `V(x,θ(x))` 保留：主项 `Vθθ dθ⊗dθ`、材料二阶项、两个有序材料/角混合项及 `Vθ D²θ`。`PulseAcceleration` 从实际 twice primitive的二阶角导数识别 `aK`。`PulseStageHessian.stage_second` 再给同一实际 `P+μZ+μ²W` 的完整 Hessian：旧 `D²P`、脉冲主项和所有慢项，以及由真实旧 dual lift形成的切向伴随 Hessian。该伴随项包含 `H` 的二阶读取、两个有序乘积项及 `H D²lift`；它没有被直接丢弃。

这些等式允许 `μ=0`、负 `μ` 和零相位协向量。独立消费者使用真实非线性材料项、非线性相位以及非零 cos加速度；旧图取实际浸入，周期及零均值也在消费者内证明。完整 H6 的 pulse有限阶小量仍须为这些慢项、旧行及新 normal polar合并定价。

`PulseWidthChain.reading_fderiv` 则精确证明任意非零 signed `r`：

```text
D[r f(u,ψ/r)](v) = Df(u,ψ/r)(r Du(v),dψ(v)).
```

其统一估计对所有 `r>0` 给 `‖r f‖≤rC` 与 `‖D[r f]‖≤C max(r‖Du‖,‖dψ‖)`。`PulseWindowPhysicalBudget` 将此用于同一个实际双位置 `(aU,H·lift)`，材料 raw包括旧 `F,dψ` 决定的真实 lift；没有要求 `ψ/r` 的值或物理 jet统一有界。实例检验 `r sin(x/r)` 在零点的实际导数恒为 1，并用一条实际浸入线及非零旧切提升检验窗口双位置。

这两条 local physical 估计不自动把第3节的全局固定-r阈值提升为所有r的同一阈值。下一条桥须从原 `DF,D²F,dψ,D²ψ` 及真实材料字段价格生成 lift及其导数预算，再在原 `g` 的有限图册中统一。该义务没有藏在本批结论中。

## 6. 复用、实际构建与继续的首个未闭合节点

依赖 pins与许可证边界保持原 `Reuse.md`：Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`（Apache-2.0），global-embedding-lean export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`（根 LICENSE 未找到，按组件及 THIRD_PARTY 边界记录）。本仓实际 `Reference.HeightPathControl`、`HeightStability`、`MetricReserve` 与原 `NormalPolar.Smooth` 等供应均实际从源编译并由独立消费者导入。`logs/stability-dependency-audit.json` 覆盖本批 91 个本仓传递 import，无遗漏的本地新依赖或被改动的未选依赖。

在仓库根复跑：

```bash
flock /workspace/scratch/a3cfae24eb6f/source/lean-compile.lock \
  python -u CriticalEmbedding/Installation/Verification/verify_stability.py \
  --lake /workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin/lake \
  --packages /workspace/scratch/a3cfae24eb6f/source/package-overrides.json \
  --log-stem stability-recheck
python CriticalEmbedding/Installation/Verification/audit_stability.py stability-recheck
```

验证脚本真实构建隔离 `StabilityChecks`、严格重编24源，再执行默认 `lake build`，共26条命令。审计脚本核对原始日志、全部源码前后hash、81项精确查询及标准公理闭包。失败尝试保留在原始日志，只有明确 exit0 的最终记录算作通过；实际发布前后结果以相应 receipts为准。

前批 `7e54e3` 的177文件全文/blob回读和27条发布后实际命令全通过，其原日志 SHA256 为 `75a14643dd6df3d3953ee36e1dec0ae807e6e330def7e975446e549333d57028`，发布后收据随本批归档。本批发布后收据只能在发布后产生，随后续提交归档。

**I04 首个全局缺口仍为** 同一独立预留 `g′` 的

```lean
∃ f : M → E (2*n-1),
  Reference.Draft.c1Realizes g' f ∧
  Reference.Draft.approximationContract g' f
```

更早的全局水平浸入几何输入由其他认领负责，本批未将其消去。按安装 TeX源顺序，1971–1993仍缺一个同时满足全部 held/pulse/residual/master、mask、donor、秩、符号窗口、有限角测试和物理双速度裕量的同一联合选举 section。完整pulse H6、terminal H7、真实有限阶段 record、后续纠正/极限和绝对 `n₀` 仍需闭合。没有可供查询的已证明 Theorem 1；默认 build成功不等于主定理证明。

原三名直属与根继续在原路径推进实际剩余证明。完整普通圈估计、一次脉冲闭嵌入或这一批发布均不是整个目标的终点。

## 7. 已完成的发布前实际验收

显式 `StabilityChecks` Lake 目标 3925 jobs、24 个源逐文件严格重编、默认 Lake 2608 jobs，26 条实际命令全部 exit 0。81 项公开声明的公理查询逐名齐全，无额外项、遗漏项或非标准公理，全部只含 `propext`、`Classical.choice`、`Quot.sound` 或空闭包。源码前后 SHA256 与冻结的每个 blob一致。原日志 `logs/stability-prepublication.log` 的 SHA256 为 `a3c140a408822dd2860fd9f792202bff4935db7dbfc8f1bd3a942d03413e5408`。发布后需要对所发布 SHA 逐文件全文/blob回读并重跑同一组命令，尚未把预发布结果冒称发布后结果。

| Producer | theorem | 数据 | 冻结 Git blob |
|---|---:|---:|---|
| `H1FixedCoverTransport` | 5 | 1 | `be7f6c6c490800be18a9f2d15671583b559b16c4` |
| `H1PrimitiveTransport` | 4 | 0 | `8b801fef2a0669fa7569f98ad9ad0fdfc82d3fd4` |
| `H1SignedGramWindow` | 5 | 0 | `9a093b4a55c781851a5162ec54f5f0b45d708a39` |
| `H1SignedBatch` | 2 | 1 | `8c13261585c3a3a630688f2c20be6a64017a1c94` |
| `NativeShapeJetIdentity` | 2 | 3 | `135c4f2dc08ddbd5804da2222ba30d232c03efce` |
| `NativeCircleProfilePrice` | 2 | 0 | `f0a1730c2b8e01976aaef0452a0ad70be93c32f1` |
| `NativeShapeJetAssembly` | 3 | 0 | `781cfb85e5089b70ecdf9fa2c9f370cf8ee3362b` |
| `NativePhysicalShapeJets` | 1 | 0 | `5b07cd8175eb6a9c8c66f32dfa2e8e5f28e1daa6` |
| `NativePhysicalShapePolar` | 2 | 0 | `7e2e94673061fede1689069d35bc6788b1e1ebe3` |
| `NativeIntrinsicShapeJets` | 1 | 0 | `5cc46ffda27b61764f746fd2057ce0be6636d4f6` |
| `NativeShapePhysicalization` | 3 | 1 | `3066e8b2b962114e8970c8a2f297685cbb75c833` |
| `PeriodicJointJets` | 2 | 0 | `70c9fd986aa608b648d5e215bdb688ab0fb3d519` |
| `PulseProfileBudget` | 6 | 3 | `01e88427a78d69229d48213c1699002c3311a25d` |
| `PeriodicNativeJets` | 1 | 0 | `c1eb93cee850d498274d42594f765a752d8206fa` |
| `PulseNativeProfileJets` | 2 | 1 | `e190acf1ff106863e41ebd3b97389cdf9db4f7cb` |
| `PulseJointHessian` | 3 | 2 | `968a31b733283e1928e7146fc183ad4c72e46637` |
| `PulseAcceleration` | 3 | 1 | `8117e2682130eca48bfd4de1c6df2f578deb32c2` |
| `PulseStageHessian` | 2 | 1 | `e8423ac6831008c18643469c3d2f172a6fc2fcb9` |
| `PulseChartConsistency` | 4 | 1 | `f54fe209373712ee90d022e51f0163838d10e2f2` |
| `PulseGlobalRegularity` | 3 | 1 | `4b1a8f65ab08dba113bcbe2c789e34349c2a8658` |
| `PulseGlobalStability` | 3 | 0 | `d40507cf51aeb317f6d154a18766ff92c0b19fe6` |
| `PulseWidthChain` | 2 | 1 | `b9316da6cfd4e43b89ecb42b58b3df7849ceb56f` |
| `PulseWindowPhysicalBudget` | 1 | 2 | `99dd9a2bb44c305e46dd7941a828dd40e45409d8` |
