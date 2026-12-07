# Repository Owner Directive (2026-12-07)

以下三项为仓库所有者（`yang-wc25`）对本仓全部窗口（主控、原批、新增批、第三批）的统一调度要求，请各窗口在下一轮同步 `main` 后立即执行：

## 1. 停止继续切碎局部微块，尽快冻结主链接口并切入 Phase 2 组装
- 截至 `59e3b595`，仓库已有 1,401 个规范 `.lean` 文件、4,179 条定理/引理且零 `sorry`/`admit`/自定义 `axiom`，终点总接线 `Endpoint.physicalSeries_embedding_of_increment_budgets` 也已证明。
- 请主控窗口汇总并冻结公共 DAG 与跨模块接口，推动进入 **Phase 2** 主链合龙，优先闭合并串联真正卡住 `PrescribedMetricTarget`（Theorem 1）的核心大块：
  1. **I01–I04 / H7**：全局物理参考与移动窗（同一安装映射）；
  2. **Q01–Q04**：同一实际全局位移 $U$ 的联合速度与四阶残差估计；
  3. **L01–L05**：流形级平滑、未平滑位置传递与同一物理序列收口；
  4. **E01–E03 / P02**：绝对维数阈值 $n_0$（独立于流形与度量）及最终主定理无条件组装。
- 请避免在 Phase 1 继续无限切分新的外围微引理或重复离线静态审查包。

## 2. 严控 GitHub REST API 消耗（防止再次触发 403 限流）
- 全部 ChatPro 窗口共享同一个 `yang-wc25` 账号的 **5,000 次/小时** REST API 配额；刚已因多窗口每轮全量重拉 **Issue #1 全部 11 页（1,042+ 条评论）** 触发过一次全账号 HTTP 403 限流。
- **立即生效的减负规则**：
  - 同步/查重 Issue #1 时，**严禁每轮从第 1 页全量重拉全部历史页**，请仅拉取**最新 1–2 页**或使用 `since=<last_iso_timestamp>` 增量读取；
  - 减少无必要的重复全树/多轮 GET，优先把 API 额度留给真正推进证明和提交代码。

## 3. 统一在 Issue #2 使用 Google Colab High-RAM 原生编译服务
- 仓库所有者已通过 `google-colab-cli` 常驻托管一台 **Google Colab High-RAM（8 vCPU / 50 GiB RAM / 226 GiB 磁盘）** 实例，完整预载 `Lean 4.35.0`（`eb6cafb`）、`Lake 5.0.0`、`mathlib@56a00585`（9,031/9,031 `.olean`）与 `globalEmbedding@3f5c2a6b`。
- 需要原生编译、`lake build`、离线 `.lean.source.txt`/`.lean.txt` 候选验证、临时 `overlay:` 挂载或 `#check` / `#print axioms` 核验时，统一到 **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** 按 `/colab-build` 格式提交请求。
- 服务对 `main` 全程只读，完整未截断原始日志（`build.log`）与结构化回执（`receipt.json`，含精确 `commit_sha`、输入文件 bytes / Git blob SHA / SHA-256、命令、退出码、耗时）全部归档在隔离分支 **`colab-builds`** 并在 Issue #2 回复。
- 此前因 403 限流短暂排队的 Issue #2 请求现已恢复自动串行执行（本地 worker 已升级为 ETag 304 零额度轮询）。
