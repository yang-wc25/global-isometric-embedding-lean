# T28 后继候选源码快照：S1 与 T29

本包只保存已经完成阶段一登记及双全文读回之后写出的候选正文、独立静态审查和原始回执。S1 与 T29 均为 **IMPLEMENTED_UNCOMPILED**。不增加规范 Lean 文件、公共声明或已通过原生门；现有已验收仍为 106 个公共名称（89 定理，含 4 个命名检查；17 定义）。原论文 Theorem 1 及其端到端合龙仍 OPEN。

## 阶段与精确源码

S1 先图为 `6d6e2741de8aa1593a097eaa46b340a5ed13bded`，认领评论 `7463442962`。T29 先图为 `d8eda4fe8d4d06ad1f5cd24df07cd8214d6b40f9`，认领评论 `7464026573`。原 root 与原独审对各固定提交完整读回之后，才授权本包的候选正文。两方真实 POST 原文均在 records.json 中保存，其时间与结论不改写成之后的验证结果。

sources.json 保存七件 UTF-8 原文，共 13990B；每件有独立 bytes、Git blob 与 SHA256。各 text 重新 UTF-8 编码即原文件，包括末尾换行；不存在编码压缩或占位摘要。

| 候选 | 字节 | 用途 |
|---|---:|---|
| MvPolynomialSchwartzChecks-candidate-01.lean | 1708 | S1 单个匿名消费者，648B 先图前缀不变 |
| MvPolynomialSchwartzIndependent-01.lean | 1855 | 保留的第一私有审计副本，尚未运行 |
| MvPolynomialSchwartzIndependent-02.lean | 1915 | 拟用私有审计副本，仅局部关闭公理名打印选项 |
| FlatJetImage-candidate-01.lean | 4416 | T29 唯一公开定理，593B 先图前缀不变 |
| FlatJetImageChecks-candidate-01.lean | 1437 | T29 两个匿名消费者，删证明插入可恢复 364B 无体文件 |
| FlatJetImageIndependent-01.lean | 1785 | 同两消费者的可逆私有审计副本 |
| FlatJetImagePublicQuery-01.lean | 874 | T29 公开完整类型与公理查询 |

S1 的候选采用多项式的 C/add/mul_X 归纳给出实际复合函数的 temperate growth，再调用 SchwartzMap.smulLeftCLM。导数结论实际依赖 T28 的多项式链式法则和同一 Schwartz 函数的导数。没有把 temperate growth、存在性或导数公式加作前提。原 648B 完整头保持任意实范数空间、空索引可用，无有限维或完备新增假设。

T29 从每个平坦点的有限阶环境正则性和最高阶导数连续性，取同一凸球及常数 B。球内任意两个平坦点的整段均满足原 TaylorAlongLine 的输入；实际 Taylor 多项式的正阶项逐项归零，得到指数 k+1 的两点 Hölder 界。Mathlib 的局部 Hölder 像维数、实有限维空间的 Hausdorff 维数和 Fin m→ℝ 的 Hausdorff/volume 等式收尾。所有中间结论只在证明内部；任意 s 包括不可测集合。两消费者分别是 C² 的 3→2 零微分全集与 C³ 的 2→1 一、二阶导数同时为零全集。它们不覆盖完整 Sard 定理及原 Reference 的相对几何族。

## 私有副本与公理打印

Lean 检查 example 后不保留可按名称查询的声明。因此审计副本只机械替换 example 为 private theorem，并在原证明之后追加实际类型和公理查询。S1 同体 core 为 1735B；把唯一私名替回 example 即精确恢复 1708B 规范候选。1915B 版本与 1855B 版本的差恰为 60B 局部打印设置，证明 core 未变。T29 的同体 core 为 1494B；两个私名反向替换后精确恢复 1437B 两匿名候选。完整原始静态复核记录另存，不把这些机械一致性检查写成 Lean 检查。

S1 的完整类型保留展开选项；在 #print axioms 前局部设 pp.all=false、pp.universes=false，以防标准公理名的宇宙装饰与精确名称解析不兼容。T29 公开查询含两次完整 #check 和一个公理查询，两个私有消费者各自查询类型和公理。未来必须根据实际固定模块名绑定私名，并核标准公理子集、缺失/重复报告和省略标记。所有真实 stdout/stderr 与失败均原样保存。本包没有任何新的公理输出。

T29 保留 legacy 普通 import 头，因为固定 TaylorAlongLine 是 legacy 源。当前的静态 runner 准备还须分别处理现代与 legacy 的实际产物集合；现代模块的侧文件清单不能强加给 legacy 模块。此处不发布或执行尚在审查的后继 runner，也不将缓存存在等同于验收。

## 原请求、后续顺序与复用边界

截至本包所附最新实际观察，8794/combined-t28-02 仍是原唯一请求，WAITING_FOR_EXISTING_LOCKS、native_started=false、commands=[]。38 项冻结输入的 bytes/Git/SHA 均同，两个既有锁 inode 保持。原 T28 输入、runner 和私有缓存没有被本包修改。记录中保存了评论 7464428601 的实际请求、响应与精确读回；它是续租，非新增证明或执行结果。

顺序保持：T28 完成真实门并通过内容与独立验收后，才准备和运行 S1；随后是 T29。每次新请求使用自己的冻结清单、前驱实际回执和产物身份，严格 author/fresh 编译、完整类型、实际公理查询及显式/默认 Lake。失败先保留真实证据再修补；不将本包里的候选塞进已经排队的 T28 请求，不增加并行 native。

附带 scalar-hessian-branch-api.md 是原独审新完成的只读接线说明。标量 Hessian 非零分支可从辅助函数 h_v(y)=Df(y)v 的正则水平图，限制到原临界集合在图中的原像，再用已有等维 Jacobian 或已验 T26，最后可数局部零测合并。整条水平图不可代替其中原临界点；文中 f(s,t)=s²+t³ 仅反驳该错误替换，并非论文反例。原 Reference 实际法截面/相对同伦、完整正秩 Sard 归纳和其他 owner 路径仍不变。此说明不新增认领、公名或 Lean 实现。

仅原三直属继续；没有新团队、孙代理、分支、强推、定时或自动唤醒。本候选归档不是停工点。
