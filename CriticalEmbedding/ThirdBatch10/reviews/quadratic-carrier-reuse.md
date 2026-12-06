# N02.J6e 实二次载波复用审查

审查对象为 `notes/proof/quadratic-real-carrier-consumer.lean.txt` 的单个匿名头（869 B，SHA-256 `0cdce93ab92c4817c7f36c346d9f8b3a22c68d447061e2ac79aacbb4d0e0d4b5`）。固定项目、globalEmbedding 和 Mathlib 的已核实现中未见同一集成检查。复用角色的历史 Issue 快照覆盖 785 条，主控已全文补至 814 条，登记前的新评论仍由主控复核。

旧交接 `actual-phase-chart-costs.md` 已给平移相位的一阶公式。P04 的 `quadraticPhase_hasFDerivAt` 证明对称 H 下 Dq(u)=ofReal∘ξ+H(u)，`quadraticPhase_contDiff` 给光滑性。取 φ(x)=Re(q(x−p))，与平移导数及 `Complex.reCLM.hasFDerivAt` 复合得到 Dφ(x)=ξ+reCLM∘H(x−p)。

匿名检查的作用是把此 φ 代入 `normalized_carrier_fderiv_and_jet_bound`。取 Unit 标签、`Finsupp.single () (1 : ℤ)`、w=波长=d²、k=0。由 d>0，单项之比 d²/d²=1。第一投影给头中同一 a=exp(iφ/d²) 的真实归一化 fderiv，κ(x)=ofRealCLM∘Dφ(x)。两端相减恰得 ofRealCLM∘reCLM∘H(x−y)。`LinearIsometry.norm_toContinuousLinearMap_comp`、`ContinuousLinearMap.opNorm_comp_le`、`Complex.reCLM_norm`、`H.le_opNorm` 和 `dist_eq_norm` 给系数 1 的 ‖H‖ dist(x,y) 界。

J6d 给一般相位的线段 4H 界。本头针对一个固定观察空间中的给定 ξ、H、p、d，检验精确场以及随实际 H 变化的常数。原 #8 的材料系数、换图与复 Gaussian 仍归原节点；该 Gaussian 保留 q 的虚部，待释放提案中的缩放为 q(d⁻¹(x−p))。此票仅评估接口复用及匿名集成价值，不构成原生通过或认领。
