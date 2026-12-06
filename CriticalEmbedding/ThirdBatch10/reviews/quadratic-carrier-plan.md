# N02 的单标签实际二次相位检验（未登记）

逐字匿名无体头见 quadratic-real-carrier-consumer.lean.txt。此案可在原 #8 尚未释放 Gaussian/Schwartz 叶时独立评价；它只代入已公开 P04 的实相位与 N02 的实际归一化导数。结论是所有中心平移与正宽度 d 下的精确场以及全域两点差，常数直接是实双线性复值 CLM 的 ‖H‖，无需抽象的 C²/Hessian 输入、σ 或正定性。此处是 exp(i Re(q)/d²)，不误用带衰减的 exp(i q/d²)。2620 行写 w=d²；3132–3136 行明确在剥离完整标量时保留真 chirp。相位已经在单个固定观察模型，真实变图或抽样未在此实现。

1. **P04 真实实相位的导数。** 取 φ(x)=Re(P04.quadraticPhase ξ H (x−p))。P04/QuadraticPhase.lean 29 的 quadraticPhase_hasFDerivAt 给 u=x−p 处的 Complex.ofRealCLM.comp ξ + H u；与平移导数 (hasFDerivAt_id x).sub_const p 及 Complex.reCLM.hasFDerivAt 复合，得 Dφ(x)=ξ+Complex.reCLM.comp(H (x−p))。两项分别为 CLM，实部-实嵌入复合为恒等，由逐点连续线性映射外延核对。由 quadraticPhase_contDiff 给 φ 的所需 C¹。
2. **真实 N02 的点值。** 取标签类型 Unit、m=Finsupp.single () (1:ℤ)、常相位族 φ、波长函数恒为 d²，公开 normalized_carrier_fderiv_and_jet_bound 的 w=d²、k=0。d>0 给 w>0。Finsupp.support_single、single_eq_same、Finset.sum_singleton 将其真实 carrier 整函数收缩为头中 a，d²/d²=1 后 N02 的第一结论和步骤 1 给精确 κ。这个调用须真实使用公 theorem；单独用指数链式微分会绕开所检接口。
3. **两点差与范数。** 同一 p 和 ξ 在两端相消，H 线性给 H(x−p)−H(y−p)=H(x−y)。ContinuousLinearMap.comp_sub 与点值等式将差识别为 Complex.ofRealCLM.comp (Complex.reCLM.comp (H(x−y)))。Complex.ofRealLI.norm_toContinuousLinearMap_comp 保持外层范数；ContinuousLinearMap.opNorm_comp_le、Complex.reCLM_norm=1 与 H.le_opNorm 给 ‖H‖‖x−y‖，用 dist_eq_norm。该界随真实 H 变化，且与 d 和 p 无关。
4. **进口与查重。** 需要 N02、旧 P04.QuadraticPhase、Complex.OperatorNorm（显式提供 reCLM_norm）。固定基准树对 quadraticPhase 的 Lean 使用只在 P04 原文件和其声明审计；既有交接 notes/reuse/actual-phase-chart-costs.md 已给上述数学公式；原始 P04 的 Lean 只给 q 本身的微分，N02 只给任意真实净标签。这一匿名例具体检查两口能对接并且实双线性 Hessian 范数不损常数。它不重复 J6d 的一般 4H 段界，也不新增公共定理；若原 owner 已有同一实际检查，则仅沿用它。

N02 公共头已发表冻结；作者原生首轮失败已归档，续跑尚无通过记录。此候选未申请认领、未写证明体/规范 Lean，未进行原生操作。
