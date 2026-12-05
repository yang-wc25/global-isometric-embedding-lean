# #7：同一实际图的所有宽度窗口、重叠 H1 支付与脉冲真实慢项

本记录接续 `Stability.md`，不重做第一阶段台账。基线为真实 main `ab0c4dd3d0481f25f55060186398f905d644fadd`，固定论文仍为 `60a95780c6dbbfca98a43b67b6837965cf17ff1d`。仅修改 `CriticalEmbedding/Installation/`；隔离检查入口不加入公共入口、Lake 或未冻结的公共 DAG。

本批冻结 13 个 producer：31 条公开 theorem、7 项数据声明；加 `UniformityChecks` 共14个严格源码、38项完整签名和公理查询。具体名称、行号、imports、Git blob、SHA256 在 `UniformityValidation.json`。以下结论是已证明叶子及其真实组合，不是任意流形主定理或完整安装 record。

## 1. 重叠支撑的 H1：只有真实正交性删除主项交叉

全局前置为 TeX 257–274，安装依赖为1971–1993、2034–2063。`H1OrthogonalRows` 在同一旧浸入 `P` 的真实法向纤维中取 `2k` 个正交单位列，显式要求 `2k≤N−n`。每一对列产生实际 primitive；相位可以完全相同，幅度支撑可以完全重叠。它证明有限和的真实微分分解为 `J+R`，其中主项的 Gram 正好是

```text
Σⱼ aⱼ² dφⱼ⊗dφⱼ。
```

只有不同列对之间的正交主项被消去。余项仍为完整的

```text
〈Jv,Rw〉 + 〈Rv,Jw〉 + 〈Rv,Rw〉，
```

每槽实际频率的倒数都保留。列对来自原 `P` 的局部法向图，无全局平行化前提。

`H1OrthogonalBatch` 从同一原度量、实际有限幅度、相位、局部列和旧微分的紧致预算先取得 `C>0`。随后所有 `fⱼ≥L≥1`、`|λⱼ|≤ρ≤1` 共用：位置差 `≤ρC/L`、完整双槽 Gram 误差 `≤ρC/L`，微分差 `≤ρC`。这里的 `C` 包含真实 `daⱼ`；本批没有将它误称为只依赖幅度 C0 上限的统一价格。

独立非空实例使用同一幅度与相位、完全重叠支撑、不同频率 `L` 和 `2L`、signed 幅值 `−ρ,+ρ`。主支付实际为 `2(ρa)²dφ⊗dφ`。另一实例先从紧源实际浸入及余维库存产生四个法向列，再用相同角读取两对列。两种实例均保留完整慢项交叉。

## 2. 同一原 F,g 的全局窗口先于所有 r 和任意角偏移

定位 TeX 2057–2063、2246–2273、2331–2342。`PulseWindowOriginalJets` 从旧图、物理相位及真实原始材料字段推导旧 dual tangent lift 的价格，输入为 `DF` 的实际紧数值类 `firstJets`、`dψ` 的数值球、`rD²F`、`rD²ψ` 与原始材料的一阶加权预算。它不假设 lift 或位移已满足导数估计。

`PulseWindowChartBudget` 用旧浸入和原函数在一点的真实 C2/C1 germ，通过连续性取得整邻域的数值类，再推导同一实际物理位移：值预算有因子 `r|μ|`，一阶预算有因子 `|μ|`。在零权处只读取 `wᵢvᵢ`，不要求未加权弱方向光滑。

`PulseWindowGlobalBudget.exists_global_displacement_budget` 对固定的原光滑浸入 `F`、独立给定 `g` 及同一实际材料，先取得 `C>0`，然后同时量化

```text
任意 0<r≤1，任意 |μ|≤1，任意 θ∈ℝ。
```

实际角偏移通过原物理势 `ψ+rθ` 实现，其 `dψ,D²ψ` 不变。唯一全局映射是已证明图册一致的 `globalMap`，位移 `d=G−F` 满足

```text
‖d(x)‖ ≤ C r|μ|，   ‖mfderiv d(x)‖g ≤ C|μ|。
```

所有图均为实际 maximal-atlas chart；先证明各图的局部预算，再利用原 `g` 的有限图覆盖统一。复用的精确本仓声明是 `CriticalEmbedding.Endpoint.exists_uniform_intrinsic_chart_budget`，并非 endpoint 主定理。该文件的传递本仓闭包为6个文件，均与基线 blob一致，无 Installation 回边；证据为 `logs/pulse-window-global-budget-dependency-audit.json`。这条跨目录候选依赖等待主控确认公共 DAG，本窗没有修改 Endpoint 或公共入口。

`PulseWindowEmbedding.exists_uniform_width_embedding` 再在 **所有 r、μ、θ 之前** 选同一 `δ>0,b>0`。对 `|μ|<δ` 的同一实际 `G` 同时证明：全局 C∞、闭嵌入、真正微分单射、原 `g` 的高度裕量 `(cb/2,db/2)`，以及 `b‖v‖g≤‖dG(v)‖`。空源、不连通或不可定向源没有被排除。

独立消费者使用 `rⱼ=1/(j+1)`、`θⱼ=j²`、同一个严格负的 `μ` 和零权处任意坏弱截面，逐项检验所有上述结论；并在任意真实图证明 `ψ+rθ` 的旧 dual lift 与原 `ψ` 相同。这是保留给定实际 `F` 的检验，不是无前提生产任意闭流形的 `F`。

量词边界：本批 `C,δ,b` 仍可依赖已固定的原 `F` 和材料。论文还需要在 `A` 与一次 H2 选出的 `u` 之前控制整类原始数据，以及实际多阶段旧图随先前参数变化时的共同数值类。这一步在另一个隔离源继续证明；单个固定图的所有宽度窗口没有被当作整条安装窗口。

## 3. 真正 joint 导数支付完整脉冲慢 Hessian

`PulseMaterialHessian` 对同一实际读数 `K(c+s y,φ(c+s y)/s)` 证明二阶链式分解。将 joint 材料变量改用原半径 `r`，设 `δ=s/r`，保留四项：纯材料 Hessian 的 `δ²`、两个有序材料/角混合项各自的 `δ`，以及相位 Hessian 的真实因子 `sD²φ`。

`PulseMaterialCost` 对完整嵌套连续线性映射范数证明

```text
‖D²Z−(dφ⊗dφ)⊗(aK)‖ ≤ (s/r) B(1+3D)。
```

原始 `B` 是前一 `r` 单位的真实 joint profile 一、二阶导数，`D` 控制物理 `dφ,rD²φ`；不以沿 phase graph 的对角导数冒充独立 joint 偏导数。`PulseLocalMaterialCost` 将正则性要求局部化到实际观察点的 joint C2 与当前真实角 slice 的光滑周期性，允许材料域之外任意延拓。

`PulseJointMaterialJets.exists_joint_material_budget` 使用已发布实际 `PulseProfileBudget.fields=(aL²K,H)` 和原 raw `(p,w,wv,a)`。它在 `J,R` 后先选价格，再量化实际字段、中心、前宽度和任意 joint 角；输入仅为原 raw 在实际物理点的局部 C∞ 与前宽度加权 jets。它生产全部 `j≤J` 的 genuine joint tensors，不依赖 phase graph。

`PulseWindowNormalPrice.exists_window_normal_price` 将这些叶子合并。常数先于所有 `p,w,v,a,φ,c,s,r`；输入是原 raw 到二阶的数值预算、该物理点的权重和为1，以及真实相位 C2 和 `dφ,rD²φ`。实际 window acceleration 的周期、均值零和 profile 预算均由定义推导。输出是同一实际 `Z` 的完整双线性 Hessian 残差 `≤(s/r)C`。

独立消费者包括非线性物理相位、非零 cos 加速度、不同新旧半径、允许观察域之外不连续的材料延拓，以及单一真实 window 与任意 signed 材料值。这里已消去零阶 normal Hessian 的 profile 价格输入；完整有限 J、切向 companion、旧行、new polar 及度量账仍需继续合并。

## 4. 紧参数积分与旧行收缩保持真正小因子

`CompactIntegralJets.integral_hasFDerivAt` 以实际积分和实际 `fderiv` 为对象，利用物理点附近紧球乘紧角区间生产支配函数，再调用 Mathlib 的 `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`。它没有添加一个未经生产的可微积分假设。

`integral_material_jet_bound` 对任意阶递归使用真实导数及 germ 相等，证明单位区间积分的材料 tensor 范数价格保持系数1。需要的高阶正则性为原联合 integrand 在开材料域上的 C∞；常数无需另设正性前提。独立消费者使用非线性 `x²t` 的真实平均 `x²/2`，以及非零一次材料 tensor 的界。

`PulsePrimitiveJets` 将该结果应用于同一个 literal 加权周期积分。对任意 nonzero signed 周期 `T`，角平移保持全部 joint tensors，因此

```text
原 DʲK 的共同价格 C
  → Dʲ(LK) 价格 |T|C
  → Dʲ(L²K) 价格 |T|²C。
```

所有材料、角及混合槽都包含在 tensor 中。对真实材料依赖的连续线性行 `R(x)`，先逐点证明 `R(x)L²K=L²(R(x)K)`，再用开域 germ 保持所有导数；输入只需真正收缩场 `R(x)K(x,θ)` 的小 joint 价格，不替换成 `‖R‖‖K‖`。独立消费者使用非恒定 `R(x)=(1+x²)fst` 与 `K=(εcosθ,A sinθ)`，第二分量的 `A` 任意大，而全部有限阶 row 价格仍保留 `|ε|`。

这还需接到同一旧图的真实 Hessian row、原幅度及 phase graph，才能得到整个脉冲 Gram 的有限阶二次 charge；没有把抽象 CLM 结论直接声称为完整 H6。

## 5. 复用 pin、验收与精确未闭合节点

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)，Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`（Apache-2.0），global-embedding-lean export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`。export 根 LICENSE 未找到，依原 `Reuse.md` 的组件/THIRD_PARTY 边界记录，不统一冒称 Apache。`logs/uniformity-dependency-audit.json` 核对99个本仓 import 闭包，无漏掉的新源或未纳入的改动依赖。

在仓库根复跑：

```bash
flock /workspace/scratch/a3cfae24eb6f/source/lean-compile.lock \
  python -u CriticalEmbedding/Installation/Verification/verify_uniformity.py \
  --lake /workspace/scratch/17c4b3643eda/toolchain/lean-4.35.0-linux/bin/lake \
  --packages /workspace/scratch/a3cfae24eb6f/source/package-overrides.json \
  --log-stem uniformity-recheck
python CriticalEmbedding/Installation/Verification/audit_uniformity.py uniformity-recheck
```

显式隔离 Lake 目标、14 源逐文件严格重编、默认 Lake 合计16条实际命令，只有明确的完整 exit0 receipts 计为通过。发布后逐文件全文/blob回读及重编结果随后续提交归档，避免递归收据。前批 `ab0c4dd` 的150文件回读及26命令发布后全0收据随本批保存；原日志 SHA256 为 `dcb3cf530b2574be54b2caa44a5b18b66041a59abbe3aa3a5090ea827690f5e8`。

**I04 第一个未闭合全局声明仍是：**对于独立预留的同一个 `g′`，生产

```lean
∃ f : M → E (2*n-1),
  Reference.Draft.c1Realizes g' f ∧
  Reference.Draft.approximationContract g' f
```

而不把 `f` 或这个存在性当作新公理。更早的水平几何由对应认领对齐。本窗按 TeX 顺序的第一个整体缺口仍为1971–1993的同一联合选举 section，同时满足所有实际角色、mask/donor缓冲、秩与符号窗口和物理双速度裕量。完整 pulse H6/H7、有限实际 stage record、纠正极限和绝对 `n₀` 尚未闭合。没有已证明的 Theorem 1 可供 `#print axioms`，默认构建成功只验证现有入口。

本批核验后继续实际数值族窗口、幅度统一 H1、完整有限阶 pulse 与旧行 charge，不把单批发布或一个局部节点作为终点。

## 6. 已完成的发布前实际验收

显式 UniformityChecks Lake目标 3932 jobs、14源逐文件严格重编、默认Lake 2608 jobs，16条实际命令全部exit0。38项声明的完整签名/公理查询逐名相符，无额外项、遗漏项或非标准公理，全部仅标准三项或空闭包。源文件前后SHA256与冻结blob一致。原始预发布日志SHA256为 `6691db5826b777dc3d5df2813df2ded3566d5cb7f2e2c9b1ef78ff79350641ff`。发布后仍需全文/blob回读和重编，预发布结果不冒称发布后结果。

| Producer | theorem | 数据 | 冻结 Git blob |
|---|---:|---:|---|
| `H1OrthogonalRows` | 6 | 3 | `3a956d9add1efd984aaf640ba17491eb59159a43` |
| `H1OrthogonalBatch` | 4 | 1 | `c8aa60da6b0e762b183c81e37bc97b55c7fa4651` |
| `CompactIntegralJets` | 2 | 1 | `590de3fa1081a06baa681684fb0aaa23726a103e` |
| `PulsePrimitiveJets` | 4 | 0 | `5f26a38a8f780d214da6a08f88879215e9e2cec3` |
| `PulseMaterialHessian` | 2 | 2 | `7b8be9ed7f30763190294f86489ff68d5e6f2905` |
| `PulseMaterialCost` | 2 | 0 | `00d5fbc6ee082dba9a6a2f81415b07119d959216` |
| `PulseLocalMaterialCost` | 2 | 0 | `4491c842778452caf66c3c620cc6f93c30de88f2` |
| `PulseJointMaterialJets` | 1 | 0 | `3e862337f230b1e7ecc896de26469d9c89d0ad57` |
| `PulseWindowNormalPrice` | 1 | 0 | `7097a2df4bf10d279e36e22845592456bcc1c6a7` |
| `PulseWindowOriginalJets` | 2 | 0 | `2f22c2a4fb2a8207bd276a3f83d1aa854a87e1b9` |
| `PulseWindowChartBudget` | 2 | 0 | `d5a8aa1d55711afb073bcf42bcf6a773ff7fe4b3` |
| `PulseWindowGlobalBudget` | 2 | 0 | `5c78c3bcac2cc7e73ee2c0051e8f85332514fa8d` |
| `PulseWindowEmbedding` | 1 | 0 | `3a8619c567b8c19c62c4354882ebb0deec2703b3` |
