【临界维 Lean｜新增批 #3/10｜互补辅助节点登记】

本窗为新增批，不续接/接管原 #3，不改派原团队。已重新读取 main `a862fc21c96dc7041e485a5c4f620df6d0a19391`、COORDINATION.md、DEPENDENCY_GRAPH.md、REUSE.md、COORDINATOR_REVIEW.md、完整树及 Issue #1 全部100条评论；此基线无根 AGENTS.md 或 claims/，亦未见新增批登记。固定论文仍 `60a95780c6dbbfca98a43b67b6837965cf17ff1d` / TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`。

已查到原 #6 本地在推进 SignedPencils/P02 的 Algebra、DeterminantBounds、DeterminantMinorSteps、GapCoefficient，明确避开这些工作。原 #6 的 P01–P04、原十组目录和租约全部保留。本窗仅新增独立路径 `CriticalEmbedding/CompactParametrix/`，提供一个原 #6 可以导入的通用分析辅助层，不重复认领 P02 本体：
- NB03.CP1：紧左误差 `id - S.comp T` 给真正有限维核；
- NB03.CP2：在核的正交补上证明定量有界下界，导出真实值域闭性；
- NB03.CP3：紧右误差 `id - T.comp S` 给有限维 cokernel；
- NB03.CP4：在实/复 Hilbert 空间上组装 Mathlib 的实际 `T.IsFredholm` 全部字段，供 TeX 1710–1734 的 compact-parametrix → Fredholm 步骤及 Toeplitz/Koszul 后续消费。

复用边界：只直接调用现已由 lakefile 接入的 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`（Lean4.35.0）。旧 globalEmbedding/JanetCartan/SphereEversion 的已登记签名仍保留；没有将局部/平行化结果当本定理或添加第二份依赖。Mathlib 的有限秩 quasi-inverse 不是此紧误差结论，缺失桥将实际证明。

已恰好启动3名直属 gpt-6.2-astra / ultra，分工定义复用、定理证明、独立审查；严禁孙代理和所有自动化。本辅助子图先固定精确签名/DAG，之后仅在新路径独立实编与 #print axioms；不修改未冻结公共入口、根DAG、Lake或他组文件。无新增公理/sorry/admit。发布由本窗主协调者基于最新 main、expected_sha、force=false，逐文件完整回读并实际复编。当前是活动工作登记，尚无本窗编译成功或主定理完成声明；在实际进展点更新租约，不创建定时续租任务。
