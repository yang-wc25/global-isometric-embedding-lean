# 在 Colab 里边改 Lean 边看目标

适用于已经在 Colab 配好本仓库、Lean 4.35.0 与前置模块的工作会话。每个写证明的窗口留一个交互内核。正在同步跑长命令的内核会让新请求排队。把长构建交给 GitHub Actions，或在独立的可用环境里准备依赖。只打开可信的 Lean 源码。

## 接入现有会话

把本分支的 `scripts/lean_live.py` 放在 Colab 的 `/content/lean_live_1223.py`，或将它作为一个 Colab 单元运行。复用已完成的这一步。以下是 Colab 内核中的 Python 代码。用 Colab CLI 时，可从已有会话的 `colab repl -s 会话名` 输入，或用 `colab exec -s 会话名 -f 单元.py`。每次新开 CLI 连接都另有网络耗时。

```python
from lean_live_1223 import LeanLive
live = LeanLive("CriticalEmbedding/Foundations/Target.lean", root="/content/repo")
live.edit()
print(live.feedback(seconds=5))
```

如果显示 `checking`，稍后再调用 `live.feedback(seconds=3)`。导入不变时，请保留同一对象。切换文件、切换分支、更新依赖或重建上游后，调用 `live.close()`，然后重新打开正确的文件。服务在内存中编辑草稿，不会写入仓库。Lean 首次进入工程会加载依赖和索引，耗时可以超过一分钟。避免对同一文件同时开多个服务。

### 写证明的 agent

把文件路径换成你负责的模块。前置尚未编好时，先用一个只导入已通过模块的小例子排查局部问题。此例直接追加到上面的 Target 草稿。

```python
draft = live.source + """
example (n : ℕ) : CriticalEmbedding.criticalDim n = n * (n+1) / 2 := by
  exact Nat.zero
"""
line = len(draft.splitlines())
live.edit(draft)
print(live.feedback(seconds=3, cursor=(line, 3, "goal")))
print(live.at(line, 10, "expected"))
print(live.at(line - 1, 30, "hover"))
print(live.snippet(line))
v = live.version
print(live.replace("exact Nat.zero", "rfl", version=v, seconds=3))
```

对实际工作文件，每写完一个 tactic 或一个小引理，用 `live.replace(old, new, version=v)` 发一次唯一文本替换，或用 `live.edit(full_text)` 发完整的新草稿。行列从 1 开始，列按 Unicode 字符计。优先看 `locations[0]` 和相应位置的 `goal`。有时只需看光标处目标，可以在 `edit` 后直接调 `at`，不必等文件尾。返回的 Lean 原始范围仍按 LSP 的 UTF-16 编号。

- `checking` 期间错误数可能为零。不要当作通过。`no-report`、`setup-failed`、`disconnected` 都要检查会话和依赖。
- `diagnostics-complete` 仅表示该版本的编辑器诊断收齐且没有错误。核对警告和实际保存的版本后，仍要做正式构建和独立的公理查询。
- 如果导入报错或提示过期，核对工作树、同一提交的传递依赖及其 .olean。先构建直接前置。该工具默认使用 `snapshot=True`，按 `lake env printenv LEAN_PATH` 取得现有 .olean，在独立编辑工作区检查内存文本，不依赖每个模块都具有 Lake 构建记录。这个模式没有证明依赖是最新的。需要 Lake 检查构建记录时，创建实例加 `snapshot=False`。两种模式都不会自动重建上游。
- 超大文件可在内存里截到一个完整声明的结尾，先检查该段。合入前还原后文并验证全文件。不要修改主定理的假设，也不要提交试验占位符。

### 在笔记本里输入

在一份新打开的草稿上运行以下单元，改字后停顿约 450 毫秒即触发诊断。输入行列后点击 Inspect 可以查询目标、期望类型或悬停信息。关闭前保存需要的文字。面板保留当前输入的 `editor.value`，API 的 `live.source` 代表上一次已送出的草稿。避免同时用面板和 API 改同一缓冲区。

```python
editor = live.panel()
```

如需要导出，在 Colab 中另存到全新文件，人工核对差异后再送回对应的工作分支。不要把上述示例一起提交。

```python
from pathlib import Path
with Path("/content/my_draft.lean").open("x", encoding="utf-8") as out:
    out.write(editor.value)  # 仅使用 API 时改成 live.source
live.close()
```

## 已接入的 Colab 启动器

以下命令针对已经安装补丁的协作环境。单独下载本文件夹的客户端时可直接使用上面的 Python API。

- `hotcheck.py lean` 默认查询内存中的诊断。首次返回 `checking` 时服务仍在继续。用 `hotcheck.py lsp <session> --wait 10` 等下一批，或追加 `--line 68 --column 3 --kind goal` 查询光标状态。用 `hotcheck.py lsp <session> --close` 关闭自动检查器。
- `hot_lean.py` 对明确请求的目标做限时诊断，生成 .olean 和 .ilean 仍调用原生 Lean。两种入口均可用 `--native` 关闭预检。环境变量 `CE_LSP=0` 可以临时关闭启动器的自动接入。
- `lsp_ctl.py open/edit` 复用同一路径且前置未变的服务。用 `--restart` 强制重启。手动控制器收工用 `lsp_ctl.py close <session>`。
- 输出里 `[CE-LSP]` 带进程号、文本版本与状态。若前置变化，先重建再打开。`/content/ce_live_events.jsonl` 仅含调用元数据，`origin=selftest` 是自测，`origin=workflow` 是普通启动器调用。绕开这些启动器的任意 shell 命令不会被拦截。

## 正式验收

按仓库约定固定候选 SHA。用原有 `lean-verify.yml` 或 #778 做模块验证，保留 `lake build`、`#print axioms`、原始日志和回执。上游失败时先修第一个错误，避免并发重复投递下游。正式根定理仍按 #217 检查。

## 性能边界

在两台已有的 Colab CPU 会话里，用导入 `CriticalEmbedding.Foundations.Target` 的小例子反复切换 `Submodule.coe_sum _ _` 和 `Submodule.coe_sum p x Finset.univ`。内核中从发送更新到收齐诊断实测 0.210 至 0.257 秒。CLI 连接、排队、面板防抖和首次导入另计。另一次在真实 Target 文件的内存副本中追加错误示例，冷开到诊断约 30 秒。大型文件、耗时 tactic、导入变化和忙碌会话可能显著更慢。

[Lean LSP 扩展说明](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Data/Lsp/Extra.lean)
