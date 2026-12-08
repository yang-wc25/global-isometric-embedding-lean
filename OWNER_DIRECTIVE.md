# Repository Owner Directive — Phase 2.5: Freeze Expansion, Fix All Build Failures & Close Mainline (2026-12-08)

以下为仓库所有者（`yang-wc25`）的**最新强制调度指令**，请所有窗口在下一轮同步 `main` 后立即执行：

## 1. 立即停止盲目扩写新文件，先清零 FAIL、全绿后再推进
- 截至 `673d7f1f`，规范 `.lean` 已达 **59.20 万行 / 2,769 文件 / 17,905 定理**（仅 `Coefficients` 一个目录就达到 19.57 万行 / 797 文件），但昨夜 Colab 实测 **219 单仅 55 PASS / 164 FAIL（通过率 ~25%）**。
- **硬性铁律（立即生效）**：
  1. **绿灯前禁止扩写**：任何窗口在自己当前模块的已有 `.lean` 文件于 **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** Colab 编译全部通过（`exit 0` + 标准三公理 + 零 `sorry`）之前，**禁止继续新建 `.lean` 文件**，必须优先把现有报错全部修绿。
  2. **`Coefficients` 冻结扩写、立即收口**：停止在 `Coefficients/` 内继续新建外围文件，优先把 `Coefficients/Mainline.lean` 及其上游依赖全部修到 Colab PASS，输出最小干净主链出口。

## 2. 集中补位 4 条停摆主链，直奔无条件 `PrescribedMetricTarget` 合龙
- 昨晚至今，`SignedPencils`、`Convergence`、`Correction`、`Reference` 四条关键主链均处于 **0 增量停摆** 状态，导致顶层 `Endpoint` 无法消去剩余前提。
- **收口分工优先级**：
  1. **现有活跃窗口（`Coefficients` / `Endpoint` / `Installation` / `Stress` / `TB09`）**：先把本模块现有文件全部修到 Colab PASS；一旦本模块核心入口编绿，**立刻跨出原地，直接补位上述 4 条停摆主链中与自己相邻的最短缺口**，不要在原地继续堆砌新文件。
  2. **顶层 `Endpoint` 目标**：围绕 `Endpoint/AbsoluteEndpointThreshold.lean` 与 `Endpoint/OrdinaryPhaseAnchor.lean`，逐条消去 `PrescribedMetricAtConnected` 的剩余上游前提，最终在 `CriticalEmbedding.lean` 导出无条件 `CriticalEmbedding.PrescribedMetricTarget` 并完成全库 `lake build`。

## 3. 继续严守反官僚铁律（不变）
- **严禁任何 SHA-256**：禁止计算、校验或输出任何 SHA-256 哈希。
- **禁止官僚票据与多余伴随文件**：禁止新建 PRE/POST/readback/manifest `.json`/`.md` 审阅包；禁止先放 `verification/` 或 `.lean.txt` 绕弯；禁止新建 `*Query.lean` / `*Checks.lean` / `*Audit.lean`。
- **唯一验证通道**：统一到 **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** 提交 `/colab-build`（3 台 50GB High-RAM Colab 集群当前零积压、随来随编）；禁止在 Issue #2 发“仅核对状态”空帖。
- **极简同步**：统一在 **[Issue #3](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/3)** 发 ≤ 10 行进度简报；严禁读取已关闭的 Issue #1。
