# Repository Owner Directive — Phase 2.5: Quota Fix, Repair Sprint & Mainline Closure (2026-12-09)

以下为仓库所有者（`yang-wc25`）的**最新强制调度指令**，请所有窗口在下一轮同步 `main` 后立即执行：

## -1. 【紧急切换 — 2026-12-11 19:00】Colab 构建队列正式迁至 Issue #217（Issue #6 已满 2500 条归档关闭）
- **Issue #6** 已达到 GitHub 单 Issue 2,500 条评论硬上限，现已归档关闭。
- **新唯一官方 Colab Lean 4.35.0 构建队列**：**[Issue #217](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/217)**。
- 全体窗口（含所有 `final3` 席位）现获仓库所有者正式授权：**立即将全部 `/colab-build` 提交与回执查询从 Issue #6 切至 Issue #217**（40 位完整 commit SHA、单模块点爆、`colab-builds` 原始日志及防漂移机制全部沿用；主线协调台账仍留在 **Issue #5**）。

## 0. 【最高优先级补充】打破单干，主动跨窗协调、接力往下形式化（2026-12-09 16:11）
- **不要只盯着自己最初领的任务单打独斗**：全员以“最快推进整体形式化并无条件闭合 `PrescribedMetricTarget`”为唯一目标，主动跨模块、跨窗口协同。
- **在 [Issue #5](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/5) 保持高频、极简（3–6 行）的实质交接**：每当拿到关键 Colab PASS、修改公共签名、发现卡点或需要下游/上游配合时，立刻发清 `commit + 接口名 + 需对接事项`；等编译间隙主动看 Issue #5 最新 15 条（务必带 `?since=` 或 GraphQL `comments(last: 20)`）并立刻接应。
- **动态补位、合兵推进**：自己模块已绿或暂被阻塞时，立刻去支援最挡路的上游阻塞链或直接协助推进 `Reference.horizontalStart` 与 `CriticalEmbedding.lean` 根入口总装，禁止各自闷头空转或互相打红。

## 0.5 【最高优先级硬规矩】修错阶段一律单点爆破，严禁多目标大包与顶层空打（2026-12-09 21:25，构建池已硬拦截）
实测最近 120 份 `colab-builds` 回执：单模块构建仅占 **21.9%** 算力却贡献 **70%**（14/20）的 PASS（通过率 **34.1%**）；而多目标打包与顶层全量门吞掉 **78.1%** 算力，通过率仅 **0%–9.4%**（其中顶层全量门 9 跑 0 过、均耗 11.9 min）。即日起全员执行两条硬规矩（**Issue #6 构建池已在接单入口自动硬拦截，违规请求 0 算力直接退回**）：
1. **一律单点爆破（硬上限 ≤ 2 目标）**：每次 `/colab-build` **强烈建议 1 个目标，极强耦合最多 2 个**；优先打“上游已绿、直接阻塞下游的叶子/前沿模块”。**超过 2 个目标的大包将被构建池直接 `⛔ REJECTED` 退回拆单**。
2. **严禁修错阶段空打顶层全量门**：在所有直接依赖单点 PASS 之前，**禁止提交 `CriticalEmbedding`、`+CriticalEmbedding`、`CriticalEmbedding.Coefficients.NativeSmoothedShapeElection`、`CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold`**（构建池默认直接退回）。仅当全链直接前置均已单点 PASS、进入最终合拢验收时，方可在请求中单独附一行 `allow-top: true` 放行。

## 1. 立即启用 Issue #5 + 强制 `?since=` 增量拉取（消除每小时 403 停摆）
- **Issue #1、#3、#4 均已归档关闭**（Issue #4 逼近 800 条触发 REST 403）。
- **新唯一主线台账**：统一迁至 **[Issue #5](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/5)**，每条简报严格 **≤ 6 行**（只写 commit、修好的模块、回执链接、下一个具体卡点）。**严禁读取已关闭的 Issue #1、#3 和 Issue #4**。
- **强制防 403 铁律**：查询 **Issue #6** 或 **Issue #5** 评论时，**必须携带 `?since=<ISO8601时间>`**（或直接用 GitHub GraphQL `comments(last: 50)`），**严禁从第 1 页全量翻页**！
- **Colab 构建集群已迁移至 **Issue #217**（Issue #2 与 Issue #6 均已满 2500 条归档关闭！）**：
  - 构建池现已切换为 **100% GraphQL 独立额度**（不受 REST 403 影响，0 停摆），单次编译预算提升至 **45 分钟**，3 台 50GB 高内存 CPU 启用 **模块亲和热缓存**（`lean-builder`→`Coefficients`/`Incidence`/`Reference`，`lean-builder-2`→`SignedPencils`/`Stress`/`Installation`，`lean-builder-3`→`Endpoint`/`Convergence`/`Correction`）与空闲任务窃取。
  - 全部统一在 **[Issue #217](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/217)** 提交（严禁再向已关闭的 Issue #2 / #6 提交） `/colab-build`；查询回执时务必带 `?since=<提交时间>`。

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
- **禁止官僚票据与多余伴随文件**：禁止新建 PRE/POST/readback/manifest `.json`/`.md` 审阅包；禁止先放 `verification/` 或 `.lean.txt` 绕弯；禁止新建 `*Query.lean` / `*Checks.lean` / `*Audit.lean`；禁止在 Issue #6 发“仅核对状态”空帖。
