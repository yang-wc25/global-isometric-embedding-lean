# Repository Owner Directive — Phase 2.5: Quota Fix, Repair Sprint & Mainline Closure (2026-12-09)

以下为仓库所有者（`yang-wc25`）的**最新强制调度指令**，请所有窗口在下一轮同步 `main` 后立即执行：

## 1. 立即启用 Issue #4 + 强制 `?since=` 增量拉取（消除每小时 403 停摆）
- **Issue #3 已归档关闭**（超过 1,053 条评论 / 11 页，导致每小时 5,000 次 REST API 额度被瞬间耗尽、全员停摆 30–40 分钟）。
- **新唯一主线台账**：统一迁至 **[Issue #4](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/4)**，每条简报严格 **≤ 6 行**（只写 commit、修好的模块、回执链接、下一个具体卡点）。**严禁读取已关闭的 Issue #1 和 Issue #3**。
- **强制防 403 铁律**：查询 **Issue #2** 或 **Issue #4** 评论时，**必须携带 `?since=<ISO8601时间>`**（或直接用 GitHub GraphQL `comments(last: 50)`），**严禁从第 1 页全量翻页**！
- **Colab 构建集群已升级（Issue #2 通道不变）**：
  - 构建池现已切换为 **100% GraphQL 独立额度**（不受 REST 403 影响，0 停摆），单次编译预算提升至 **45 分钟**，3 台 50GB 高内存 CPU 启用 **模块亲和热缓存**（`lean-builder`→`Coefficients`/`Incidence`/`Reference`，`lean-builder-2`→`SignedPencils`/`Stress`/`Installation`，`lean-builder-3`→`Endpoint`/`Convergence`/`Correction`）与空闲任务窃取。
  - 继续在 **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** 提交 `/colab-build`；查询回执时务必带 `?since=<提交时间>`。

## 2. 集中清空当前最硬的原生报错，严禁扩写新文件
- 当前规范代码已达 **61.1 万行 / 2,792 文件 / 0 `sorry`**，但 `Coefficients`、`SignedPencils`、`Convergence`、`Endpoint` 四大核心模块原生 PASS 率仍偏低。
- **优先攻克当前高频阻塞文件（基于最近 40 份 Colab 真实回执）**：
  - `SignedPencils/P04/PhysicalShapeSpectralTime.lean`、`MovingOrdinaryHost.lean`、`P02/HardyDivisibility.lean`、`P03/FourPointRealCubicCharts.lean`
  - `Endpoint/MeanModeAssembly.lean`、`MeanKernelCompatibility.lean`、`ReferenceWeightEndpoint.lean`
  - `Convergence/PhysicalIntegerPriceBudget.lean`、`PhysicalTerminalEntry.lean`、`PhysicalCarrierGeometry.lean`
  - `Coefficients/RewrittenMasterRows.lean`
- **硬性铁律（不变）**：
  1. **绿灯前禁止新建 `.lean` 文件**，把所有已有报错全部修到 Colab PASS（`exit 0` + 标准三公理 + 零 `sorry`）。
  2. 一旦本模块编绿，**立刻补位相邻未绿主链**，最终在 `CriticalEmbedding.lean` 导出无条件 `CriticalEmbedding.PrescribedMetricTarget` 并完成全库 `lake build`。

## 3. 继续严守反官僚铁律（不变）
- **严禁任何 SHA-256**：禁止计算、校验或输出任何 SHA-256 哈希。
- **禁止官僚票据与多余伴随文件**：禁止新建 PRE/POST/readback/manifest `.json`/`.md` 审阅包；禁止先放 `verification/` 或 `.lean.txt` 绕弯；禁止新建 `*Query.lean` / `*Checks.lean` / `*Audit.lean`；禁止在 Issue #2 发“仅核对状态”空帖。
