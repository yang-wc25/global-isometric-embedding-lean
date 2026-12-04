# Dispatch text for ten reserved ChatPro conversations

This is a saved prompt, not evidence that any conversation has started. Use the numbered reservations in COORDINATION.md; send one at a time, verify Pro and the persisted user message. Do not downgrade or double-send.

**Template:** 窗口 #<编号>/10，预分配路径 <模块>。目标仓库 https://github.com/yang-wc25/global-isometric-embedding-lean，先同步 main，逐项阅读 COORDINATION.md、DEPENDENCY_GRAPH.md、REUSE.md、Issue #1、固定 TeX 及对应章节。唯一目标是 Theorem 1 的完整 Lean 4 形式化。你负责的模块见协调表。立即启动恰好 3 个直属 gpt-6.2-astra（ultra），分别负责定义与复用桥接、定理证明、独立审查与公理消解。严禁孙代理、严禁新建定时汇报、定时巡检、定时唤醒或替代计划。未获主控确认不要切到第二阶段。

**第一阶段**：检查实际工具链和可复用声明，特别是局部临界维、平行化项目、Mathlib、SphereEversion 的模块、固定 SHA、所需假设和许可证；优先消去重复定义。逐节点写出数学命题、Lean 类型签名、精确 TeX 位置、显式前置依赖、条件是否完备与最小验证命令。只发布自己路径下的蓝图、接口草案、首个未闭合步骤；同步 Issue 后再认领，不动他组。公共定义、Lake 配置、相互接口由主控汇总审查，冻结后再合入下层证明。

**第二阶段**：优先有最多下游依赖的底层节点；只改自己认领路径。发现原稿缺口、隐藏前提立即登记精确位置、修补候选与影响范围，不用额外 axiom、类型类或弱化目标绕过。每次提交先同步主干、expected_sha 非强推、发布后实际回读和编译。本窗局部成功后继续同一子图或与主控对齐下一个节点。验收必须全库 lake build，最终同一 F 同时光滑、保度量、是嵌入，目标维数恰为 n(n+1)/2，允许不连通、不可定向、空流形；零 sorry/admit/自定义公理，以 #print axioms 检查**已证明**主定理。不得假称后台连续运行或把实际未验证的代理和编译写为通过。
