# #7：同一初始图的 H1 局部生产、实际脉冲与有限阶法向响应

这是 `Profiles.md` 之后的增量核查，范围仍仅为 `CriticalEmbedding/Installation/`。本批基线是实际 main `184933d88140d84ae08d323611bd2459cbeb8ae1`；固定论文为 `60a95780c6dbbfca98a43b67b6837965cf17ff1d` 的 `critical-dimension-prescribed-metric.tex`，主查 1968–2507，保留 H1/H2 的全局前置依赖。

本批有 24 个证明源、107 条公开 theorem，以及单独计数的 38 项定义/缩写。`StageChecks.lean` 对全部 145 个声明逐一执行 `#check @...` 和 `#print axioms ...`，是第 25 个严格检查源。精确声明名、源码行、Git blob、SHA256、直接 import 均在 `StageValidation.json`。这批没有修改公共入口、Lake 或公共 DAG，也没有把命题定义视为证明。

## 1. I04：固定原始度量、同一高度与同一实际更新

`exists_local_normal_columns` 从同一个光滑浸入 `P : M → E N` 的实际 `normalSpace P x` 取 `k ≤ N-n` 个正交单位列，用实际两法投影的 polar 等距搬运到一个开邻域。邻域是 `‖pr y-pr x‖<1` 的真实开集，正则性由 `P` 的光滑性推出。`exists_finite_normal_columns` 对紧源取有限开覆盖。两者没有全局法向标架、非空、连通或可定向假设；允许 `k=0`，空源由空有限覆盖处理。

`exists_horizontal_h1_patches` 在 `n≥3`、给定同一水平浸入 `P:M→E(2*n-1)` 后先选这个覆盖及法向二架，再量化独立光滑正定度量 `g`、任意紧支撑幅度、实际相位及精度。它实际调用 Reference 的 `eventually_primitiveCorrection_of_compact_support`，消去该 H1 调用原先外给的五个法向帧证书。`exists_horizontal_h1_margin_patches` 还从 `g` 和同一 `P` 推出共同浸入楼板 `β>0`，选一次误差 `min ε (min (β/2) (κ/2))`，实际更新同时满足：

- C0 位移 `< ε`；
- 原始 Gram 误差对每个切向量为 `≤ ε*g.inner x w w`；
- 新 Gram `≥ (β/2)g`，因此新微分单射；
- 若预计支付后尚余 `κg`，新残差仍 `≥ (κ/2)g`。

`horizontalH1Batch_germ` 使用 **topological supports 两两不交**，证明同一旧 `P` 上的有限和在每一点的邻域等于一个真实单槽更新，或者等于 `P`。因此 `exists_simultaneous_horizontal_h1` 先选一个共同频率下界 `L≥1`，再允许每个槽独立选择 `freq j≥L`；所得是同一个实际有限和，误差没有槽数因子。相交支撑不满足此定理的前提，不能据此删去相交项或跳过分步搬运。

`exists_fixed_height_for_horizontal_updates` 的次序是：

```text
独立给定 g
  → 同一 b、δ>0、g′、cb>0、db>0
  → 任意后来选择的光滑水平 Q
  → 同一 F = initialCriticalGraph hn δ Q b
```

这个 `F` 是到 `E(criticalDim n)` 的实际光滑闭嵌入，保留同一 `heightMargins F d cb db`，且完整双槽恒等式为

```lean
originalResidual g F x v w =
  g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w
```

高度无需随频率、水平更新或余项精度重选。非空的独立消费者使用两处真正非零且闭支撑分离的幅度，并在同一原图上分别取 `L+1`、`L+2`；同一 critical graph 的原 `g` 残差保留 `g′/8`。另检验 `Fin 0` 空族及非线性抛物浸入 `E3→E5` 的实际局部双法向列。`n≥3` 是法向二架库存，`n≥7` 是 critical height 的坐标库存，均不声称目标绝对阈值。

**仍缺的 I04 上游 producer** 是对上述实际预留度量 `g′` 的

```lean
∃ f : M → E (2*n-1),
  Reference.Draft.c1Realizes g' f ∧
  Reference.Draft.approximationContract g' f
```

局部二架、H1 单次或不交有限和不能消去这条全局存在声明。此处的 `P` 也是实际给定的浸入，未凭定义生产 `horizontalStart`。

## 2. 实际站点、编码行与先选整数角色

TeX 1971–1993、2068–2093 的 `SiteCodeMenu` 使用同一个 `receiver : Fin q → Fin 2`、实际矩阵 `C`、实际向量 `V i` 和站点截止函数 `χ`，把 `C.mulVec (V i)` 注册为 `FourPartData` 的真实编码系数。`siteSum_eq` 将同轴站点求和识别为 Incidence 的 `siteAmplitude`；`masterRows_apply`、`detector_eq_aggregate` 接到实际 master 行和两族输出，不另造独立的行表。

活跃角色要求归属正确家族且该轴上的真实编码坐标非零。不同轴可重复角色；同轴共享站点先求和再平方。独立实例实际得到共享振幅平方 `9/4`，并覆盖错误家族、正确家族内零编码、空目标轴及跨轴重复。

`elect_for_site_codes` 的允许支撑菜单先于后选 `χ,T,C,V`；一次真实数值选举给共同 `A,a,b,N,s`。后选非零编码必须落在此前允许菜单中。每族取全坐标菜单可以无条件涵盖后选向量；较稀疏菜单的支撑条件是实质义务。`exists_detecting_site_vectors` 在给定正测参数域与可数实际宿主上选同一参数，作用于真实 pulse 对角和站点聚合，独立实例使用正维实宿主。

尚需来自同一几何布局的 `receiver`、实际支撑、共同 `HasNumericalSeed`，以及把这些行注册为同一实际映射的法向列。仅有开集非空不能替代允许模板上的数值可行种子。

## 3. 普通圈：真实二阶导数、旧切向泄漏和全阶 polar 差

定位为 TeX 2034–2040、2146–2191。`NativeAccelerationJets` 把真实 C^J 控制作为带正则性的 `JetBudget`，证明乘积、双线性复合、实际一阶/二阶槽和全部 angular slow 项的估计。`NativeRadialTensorJets` 将槽估计提升为整个向量值双线性 Hessian，保留幅度、两个框架列及实际相位的全部二阶项。`NativePhysicalRadialJets` 从物理 `φ(c+s y)/s` 和前一宽度的原始场预算推导小量 `s/rPrev`，常数在后选实际幅度、场、中心、尺度与有符号 `μ` 之前。其开缓冲条件 `point(O)⊆K` 必须在使用时由真实图块验证。

旧坐标 Hessian 的切向部分不是 `O(L*)`。本批使用同一旧一阶导数 `A`、真实增量 `μW` 和新法向投影 `N(A+μW)` 的恒等式：

```text
N(A+μW) A ξ = −μ N(A+μW) W ξ.
```

`NativeTangentialFactor.normal_of_old_tangent` 中 `ξ` 是实际旧 Gram 左逆作用于该 Hessian。`NativeTangentialLeakageJets.exists_physical_leakage_jets` 从原物理 `rPrev*D²F` 的预算得到全部 `j≤J` 的 `K*(s/rPrev)`，没有把希望得到的投影差估计当作输入。`NativeCircleTiltJets` 把这一结论代入同一个真实普通圈。

`NativeSlopeJetDifference` 对实际联合场 `(t,x)↦G(t,x)` 的完整空间张量使用参数方向积分/均值估计。`NativeJointFrameJets` 实际估计 `(A(x),t W(x))`。`NativePolarDifferenceJets` 在真实 ellipticity 与原始 frame jets 下先选 `K,δ`，后选域、字段和 `0≤μ≤δ`，给出完整 `C^J` 的 `Kμ`：

- `transportRemainder(A,μW)`；
- 新法向投影减去同一个实际 old-to-new polar 算子的完整 ambient extension。

实际投影间隙由 `‖μW‖` 与旧奇异值下界推出。没有外给“polar 差的导数已经小”的假设。该有限阶 polar 定理当前用非负 `μ`；径向 Hessian 等式、直接旧切向因子和脉冲 Gram 恒等式允许任意有符号尺度，不能混淆这两种范围。

独立消费者覆盖非空物理球 `s=1/2`、实际线性势、`φ=k²` 的非零慢 Hessian、任意有限 `J`，以及两条互垂等距线的非零投影泄漏。`NativePhysicalCircleShape` 保留之前 grade 0 形状一步的真实物理入口。本批包含完整有限阶一步所需的这些生产者；完整普通圈 shape 的最终装配在后续文件单独核验，不将未冻结结果混入本批计数。

## 4. 同一实际脉冲映射的完整 Gram

TeX 2057–2063。令

```text
U(x,θ) = twicePrimitive T (K(x,·)) θ
H(x,θ) = tangentProfile T (K(x,·)) (a(x)) θ
Z(x)   = a(x) U(x,θ(x))
W(x)   = H(x,θ(x)) dualTangentLift(dP(x),dθ(x))
Gμ      = P + μ Z + μ² W.
```

`PulseStage.profiles_contDiff` 从同一个真实联合 `K` 的光滑性生产 `U,H` 的联合光滑性。它通过已证明的两种 product chart 之间的恒等映射，处理普通乘积空间与流形乘积的实例差异，没有更换几何数据。`profile_mem_submodule` 把积分留在每一点的实际完整法向纤维，无须全局法向单位。

真实速度分解为

```text
A(v) = a dθ(v) U′,
S(v) = a D_xU(v) + da(v) U,
DZ(v) = A(v)+S(v).
```

`slowGram` 保留 `⟨A(v),S(w)⟩+⟨S(v),A(w)⟩+⟨S(v),S(w)⟩`。`ParameterizedTangent.slowStrain` 还保留两个材料方向 H 导数、两次 covector 导数以及 `−2⟨D²P(v,w),W⟩`。后者涉及旧原始 Hessian 的切向部分，不能套用纯法向变分删去。

`PulseMetric.complete_metric_identity` 对任意实 `μ`，包括零和负数，证明同一实际有限图的完整等式：

```text
γ(Gμ)−γ(P)
 = μ² a² energy(K) dθ⊗dθ
   − 2μ ⟨D²P,Z⟩
   + μ²(slowGram + slowStrain)
   + μ³(⟨DZ,DW⟩ + ⟨DW,DZ⟩)
   + μ⁴ γ(W).
```

两个有序切向槽始终保留。领先非恒定速度平方由实际积分所得 `H′` 支付。此等式的条件是旧 `P` 在该点 C² 且微分单射、实际 `K,a,θ` 光滑、该点全部角度的周期/零均值，以及点附近全部角度的旧法向归属。它尚未生产任意流形上的联合 `K` 或完整 H6 的有限阶小量。

`ParameterizedTangent.full_divided_metric_increment` 另给除以 `μ²` 的精确交叉项账；该条明确需要 `μ≠0`。不能把它无条件延拓到零尺度；本批完整脉冲等式使用无除法版本。

独立非线性消费者取 `P(x)=exp x`、真正双变量 `H(x,α)=2x+3α` 和 `θ=x+1`：材料项 `+4`、旧 Hessian 连接项 `−6`、角向项 `+6`，真实混合应变为 `4`。另从积分唯一性识别正弦的两个规范 primitive 和真实能量 `1/2`；对 `K(x,θ)=(1+x)sin θ`，在角速度为零的读取点，真实材料速度仍为 `−1`。

## 5. 物理半径、居中与坐标接口

`PulsePhysicalStage.physicalMap` 的两项真实物理位移带 `rμ` 与 `rμ²`，切向 lift 使用原始 `dψ`，真实角为 `ψ/r`。`dual_coefficient_matches` 验证 native 第一导数与两份原物理导数匹配，没有多余半径。

这里 `nativePosition F c r` 的定义减去 `F(c)`。因此：

```text
physicalMap(c+r y) = F(c) + r localMap(y),
nativePosition(physicalMap,c,r)(y) = localMap(y)−localMap(0).
```

第二式不是原函数相等于 `localMap`。`native_positive_jets` 证明每个正阶完整张量相等，`physical_gram_increment` 证明实际双槽 Gram 增量相等；`same_stage_on_overlap` 证明同一坐标模型内换中心的一致性。一般非等距图变换的全局拼接在另一个后续文件处理，未混称为此条换中心恒等式。

独立实例取 `r=3, μ=−2` 和真实均值零窗口，证明旧中心的 `localMap(0)` 可以非零，而新居中 native 图在零点恒为零；并检验跨中心、双槽 Gram 和全部正阶张量。

## 6. 真实旋转及先选的统一裕量

TeX 2051–2056。`PulseRotation.rotation_eq_lineRotation` 将论文的

```text
D = k pᵀ − p kᵀ,
R = I + D + D²/(1+p·k)
```

识别为沿 `ℝp`、`ℝ(p+k)` 的两次线反射。它是满射线性等距，满足 `Rp=k`、`R(p⊥)=k⊥`，并逐点固定共同正交补。`PulseWindowRotation` 实际代入前批的窗口加速度及统一 `c,η`，局部只需要 `w_i` 与 `w_i v_i` 平滑；零权处无需平滑单位弱向量。自然性允许非满射线性等距嵌入。

`PulseRotationBudget` 的原始参数是 `(p,w,(w_i v_i),θ)`。先固定有限维 `V`、窗口数 `m`、阶数 `J` 和正阶原始预算 `D≥1`，再选统一 `H>0`，后量化实际材料域、字段和所有角读数。整数周期平移保持全部真实联合导数，因此没有角值上界。输入仅约束原始 tuple 的正阶 jets，输出才是旋转算子的所有 `j≤J` jets；未预设 K 或 R 的导数界。

独立三维实例核验 `Re₁=e₂, Re₂=−e₁, Re₃=e₃`；真实单窗另检验非恒等旋转、反射自然性以及任意角偏移共享同一有限阶上界。

## 7. 直接积分预算与真实旧行价格

`PulsePrimitiveUniqueness` 从实际导数和实际周期均值推出规范 primitive 的唯一性，不把任意原函数当作积分定义。

`PulsePrimitiveBounds` 从所有角度的原始加速度预算 `‖Kθ‖≤B` 得到：

```text
‖L_T K‖ ≤ |T| B,
‖L_T² K‖ ≤ |T|² B,
speedSquare、energy ≤ |T|² B²,
‖H‖ ≤ a² |T|³ B².
```

这些范数界对有符号或零 T 也成立；导数恒等式仍要求 `T≠0` 及其明确周期/均值条件。没有假设材料角本身有界。

`PulseLinearTransport` 将一般连续线性读数与真实积分交换。Hessian 行不是等距映射，不能只调用前批的 isometry transport。独立消费者以 7 倍读数检验实际二次 primitive 在 `π/2` 等于 `−7`。

`PulseNormalCharge.charge_eq` 给出真实法向有限更新去除整个二次 Gram 后的 `−2μa⟨D²P,U⟩`。在显示的同一 `x,v,w` 上若所有角度满足真实旧行预算 `|⟨D²P,Kθ⟩|≤|μ|err`，`charge_bound` 输出 `μ²·2|a||T|²·err`。此叶没有将某一对槽的预算自动提升为全体单位槽预算，也没有要求整个旧 Hessian 小；这些全张量/有限阶生产仍须由实际旧表提供。

## 8. 固定复用、构建与许可证边界

依赖仍固定为：

- Lean 4.35.0，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`；Lake `5.0.0-src+eb6cafb`。
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`，Apache-2.0。本批直接使用 `InnerProductSpace.rankOne`、`Submodule.reflection`、`reflection_singleton_apply`、`norm_iteratedFDerivWithin_comp_le`、区间积分与均值定理。
- `global-embedding-lean` 固定 export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`。新消费的 `NormalPolar.Smooth` 对应 `src/Probes/NormalPolar/Smooth.lean`，blob `92d4949fa735267c96c5955de54804b6fff8ea81`；已实际重新编译，随后 H1 producer/独立消费者严格导入。`Smoothing.WeightedActualProjection` 的实际供应记录在 `native-tangential-factor-r1`。该 export 缺根 LICENSE；按原 `Reuse.md` 的组件/THIRD_PARTY 边界记录，不能称整个 export 均为 Apache。
- 同仓 Reference 的实际 `HeightExistence`、`MetricReserve`、`PrimitiveMetricIdentity`，以及 Coefficients/Incidence 的真实公开生产者均以本批 main 的 blob 核对。`logs/stage-dependency-audit.json` 覆盖本批全部 114 个本仓传递 import，没有未列入发布的本地新依赖，也没有悄悄改动未认领路径。

每个 source 的完整签名由 `StageChecks` 实际输出；每个 proof 的完整公理闭包只允许 `propext`、`Classical.choice`、`Quot.sound`。数据声明和证明分开计数。失败尝试的原始日志保留，但未计为通过；例如一般 CLM 成功是 `pulse-normal-charge-r2.log` 内的 `PulseLinearTransport`，其早先单独 r1 日志确实失败。

复跑命令（仓库根）：

```bash
flock /workspace/scratch/a3cfae24eb6f/source/lean-compile.lock \
  python -u CriticalEmbedding/Installation/Verification/verify_stages.py \
  --lake /workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin/lake \
  --packages /workspace/scratch/a3cfae24eb6f/source/package-overrides.json \
  --log-stem stage-recheck
```

脚本先真实显式 `lake build CriticalEmbedding.Installation.StageChecks`，逐一严格重编 25 个源，再运行真实默认 `lake build`，共 27 条命令；记录源码前后 hash、实际退出状态和完整输出。依赖已按指定 pin 安装时可换成本地 lake 路径。脚本不更改 Lake 或公共入口。

本批实际发布前 27 条命令均以 0 退出：显式 StageChecks build 为 4164 jobs，25 个严格源逐一重编通过，默认 build 为 2608 jobs。145 项公理查询全部齐全，且只有标准三公理或空闭包；前后源码 hash 均与冻结清单一致。原始日志 SHA256 为 `94f0c8f0bc5959e64dfc7ae4bed46dda11919d4d0b94d18e51665f0bd76005d1`。可用 `python CriticalEmbedding/Installation/Verification/audit_stages.py stage-prepublication` 重新核对实际日志、全部源码 hash 与查询覆盖；此前 139 项中间检查保留为 `stage-combined-axiom-audit-r2.json`，不冒充最终 145 项验收。

前批 `184933d` 的 152 个远端全文/blob 回读及 26 条发布后实际重编全部通过，原始日志 SHA256 为 `91a1940788e511e54a4b81bc9dc92dc06bbf0a39ba57146593501adfeba2dd74`；其发布后 receipts 随本批归档。当前批的发布前/后成功与否以各真实 receipt 为准；发布后的收据只能在发布后生成，不倒填进它自身的提交。

## 9. 首个未闭合声明与继续方向

按论文源顺序，安装侧第一未闭合整体推论仍为 TeX 1971–1993：一个同一联合光滑 section，在 `M×I×T^p` 上同时生产 held/pulse/residual/master、真实 mask、full-strength donor 缓冲、所有秩/符号窗口/有限角导数测试及物理双速度统一裕量。

I04 的第一全局缺口仍是本页第 1 节显示的同一实际 `g′` 的 `c1Realizes + approximationContract`；更早的 `TM→R^(2n−1)` 水平几何 producer 也未由本批消去。普通圈完整一步的最终装配、完整脉冲 H6、终端 H7、统一实际有限阶段记录及后续纠正/极限仍需闭合。没有得到目标绝对 `n₀`，没有可供查询的已证明 Theorem 1；默认 build 成功仍包含主目标命题定义，不能替代其证明。

继续的实际文件保持同一路径，并独立验证完整 ordinary shape、实际跨图 pulse 全局映射及同一旧有限法向覆盖的扰动搬运。不会以本批交付、一次编译或等待公共冻结为完成。

## 10. 本批源码清单

下表对应 `StageValidation.json` 的全部生产者；精确公开名称与各项类型查询均在该清单和 `StageChecks.lean`。

| 模块 | 公开定理 | 数据 | 固定源码 Git blob |
|---|---:|---:|---|
| `SiteCodeMenu` | 13 | 6 | `4e58c66a59752b89059827afe2a723f904062870` |
| `H1LocalNormalPair` | 4 | 0 | `1dfa1eff78afa6820411b14bcf0bf99a98deade6` |
| `H1SimultaneousHeight` | 4 | 2 | `1c2a69e4c9d2a09d6ae23e16d4cdd11fe9c04e73` |
| `NativePhysicalCircleShape` | 2 | 0 | `511b8e7175b39f3002195d8512b25294618d6453` |
| `NativeAccelerationJets` | 8 | 1 | `ee71b7160c7c263dea1551c6d3897382b15b3701` |
| `NativeRadialTensorJets` | 4 | 1 | `c6256b3ef9b57fe7c61c156a4d63227965b3ea79` |
| `NativePhysicalRadialJets` | 3 | 0 | `a0e1b56803988317365495980dbe896d8c12ee70` |
| `NativeTangentialFactor` | 2 | 2 | `509a4f354ea1b3697a19cc876c553e07d61d1187` |
| `NativeTangentialLeakageJets` | 4 | 2 | `fa28ad2e95821627fa1fc067d1f8b0cfc77eeb86` |
| `NativeCircleTiltJets` | 2 | 0 | `d7048a87f7100abfd29298b97dbc04aa9849b931` |
| `NativeSlopeJetDifference` | 2 | 0 | `0541fb5999271a5e359391ac167220ce2d552e0c` |
| `NativeJointFrameJets` | 2 | 0 | `624e7470a99607ce5a20ce0524f19e1a598f7d7b` |
| `NativePolarDifferenceJets` | 3 | 1 | `81987403b969a1403fb6dc2cfb5e491810d83a78` |
| `PulseRotation` | 6 | 3 | `06960f75d3ec5a9b066a0bdc1aea4062e27f96d9` |
| `PulseWindowRotation` | 5 | 1 | `4800225ebed74cd3c96c173579694e41ccd3f6d5` |
| `PulseRotationBudget` | 3 | 3 | `a57459d455ceb11464e922c4ac88ad7a04d6c7b7` |
| `ParameterizedTangent` | 8 | 5 | `730d0c0af75d3cfe9edf91e891741baa7d70b88d` |
| `PulseStage` | 6 | 6 | `cf5d9df20458050e54e838e26a7b0901210b55d3` |
| `PulseMetric` | 2 | 2 | `a6d5c23e6fa4aaaab3b7f42bb3180ad12883a54b` |
| `PulsePhysicalStage` | 6 | 2 | `33e672f641c5edd243ab2d70ef792cbf9371125c` |
| `PulsePrimitiveUniqueness` | 3 | 0 | `66a92787a3c07484c29a0126c9bcfc32195110da` |
| `PulsePrimitiveBounds` | 8 | 0 | `6315cd4175926a4549dc30e4cfeadf7c29305cb2` |
| `PulseLinearTransport` | 5 | 0 | `5ea3a5c801bf7e675d03307e8bb457615d2b4b01` |
| `PulseNormalCharge` | 2 | 1 | `0f2cd9c4f0c643b13f15c0f71789b8f5488410b7` |
