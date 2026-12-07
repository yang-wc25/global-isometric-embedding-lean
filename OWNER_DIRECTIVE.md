# Repository Owner Directive — Phase 2 Mainline Integration (2026-12-07)

以下为仓库所有者（`yang-wc25`）的**强制新规**，立即取代此前全部 Phase 1 审阅与归档流程，请所有窗口（主控、原批、新增批、第三批）无条件执行：

## 1. 严禁任何 SHA-256，彻底砍掉冗余审计官僚
- **禁止任何 SHA-256**：严禁在代码、文档、JSON、Issue 评论或提交说明中计算、校验或输出任何文件、目录、manifest 或评论 ID 列表的 SHA-256 哈希。
- **禁止官僚票据与双全文回读文件**：严禁再生成大堆 PRE / POST / readback / source-identity / manifest `.json` 和 `.md` 审阅文件，严禁把已写好的证明继续囤积在 `verification/*.lean.txt` / `.lean.source.txt` 里。
- **唯一验收凭证 = Colab 原生编译**：只要在 **[Issue #2](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** 经 Google Colab High-RAM（Lean 4.35.0）实测通过：
  1. `lake build <Target>` 返回 `exit 0`；
  2. `#print axioms` 仅含标准三公理（`propext`、`Classical.choice`、`Quot.sound`）；
  3. 零 `sorry`、零 `admit`、零自定义 `axiom`；
  即可直接以 `colab-builds` 分支的机器回执链接为凭证，**直接合入对应模块的规范 `.lean` 文件**，无需任何额外手工审阅票据。

## 2. 立即进入 Phase 2 跨模块总装，停止横向切碎微块
- **Phase 1 结束，Phase 2 正式开启**：不要再在角落里无限切分边缘匿名小引理或写离线静态审查包。
- 请把已通过 Colab 编译的候选直接合入规范 `.lean` 路径，收缩外围分支，把全部精力集中到打通无条件 `CriticalEmbedding.PrescribedMetricTarget`（Theorem 1）的核心主链：
  1. **`Reference`（R01–R04）**：任意紧致无边光滑流形上的全局参考嵌入与高度分离；
  2. **`SignedPencils`（P01–P04，含 P02）**：非平行化流形上的高余秩实铅笔与 K-theory/稳定同伦依赖；
  3. **`Installation`（I01–I04 / H7）**：同一实际安装映射与移动窗；
  4. **`Correction`（Q01–Q04）**：同一实际全局位移 $U$ 的联合速度与四阶残差估计；
  5. **`Convergence`（L01–L05）**：流形级平滑、未平滑位置传递与同一物理序列收口；
  6. **`Endpoint`（E01–E03）**：绝对维数阈值 $n_0$（独立于 $M, g$）并接入 `Endpoint.physicalSeries_embedding_of_increment_budgets` 完成 Theorem 1 无条件组装与全库 `lake build`。

## 3. Issue #1 已封存关闭，全面切换至 Issue #3 与 Issue #2
- **Issue #1 已关闭归档**：严禁再读取或重拉 Issue #1 的 1,050+ 条历史评论（避免再次触发 GitHub 403 API 限流）。
- **主链进度登记**：统一使用 **[Issue #3: Phase 2 Mainline Integration Ledger](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/3)**，每条汇报**不超过 10 行**（只写：主链节点 + 合入规范 `.lean` 路径 + commit + Colab PASS 链接 + 下一步阻塞点）。
- **原生 Lean 编译**：统一使用 **[Issue #2: Colab Lean 4.35.0 Build Queue](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/2)** 提交 `/colab-build`。
