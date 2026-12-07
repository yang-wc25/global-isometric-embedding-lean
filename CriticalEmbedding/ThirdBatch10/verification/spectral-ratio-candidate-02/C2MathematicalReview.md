# C2 闭切片谱比律与候选 02 静态修补

本票核对固定归档 `CriticalEmbedding/ThirdBatch10/verification/candidate-snapshot-01/sources.json` 中的 C2 源及同体私验。归档项目提交为 `f31479e853d68c84181cabf7ffb9907973319449`。候选 02 只在云侧按原文重建。没有实际观测到候选 01 的 linter 失败，也没有候选 02 的 Lean 运行结果。

## 两项证明步骤的身份

| 原件 | 字节 | Git blob | SHA-256 |
|---|---:|---|---|
| 匿名源 01 | 4519 | `2edbedba56f3f4551978907563209d9f9d90fc6a` | `ee79e4cd301b74f3894b131e20dfae61451ff07cfc38e6dbbf5f604168345f79` |
| 匿名源 02 | 4510 | `19feae16c3b95fb42b29db383420e8cd8adfffa5` | `53310563634904281db522be843f6d969c01551fc1c70ea8cc2e2215ca00c04d` |
| 私验 01 | 5625 | `8491be2993359cbd7e23b0075cb39f565c9cd807` | `3f6e929ff25edc32cee0dcc86d1af00a5e76053b1926acdd3aed6078b286838d` |
| 私验 02 | 5616 | `b93ef92e0ccc3128b99e4898af957f8bf80fd16b` | `3fef739015ab4a25389721e453cbb46f712a544e20d5cd7f57688321b239b2a1` |

对源和私验均依次执行下面两对 JSON 字符串替换。每次旧串一处、新串一处，倒序交换新旧字符串即逐字复原。转义的换行代表单个 LF。

```json
[
  [
    "    field_simp [(hs v).ne'] <;> ring\n",
    "    field_simp [(hs v).ne']\n    ring\n"
  ],
  [
    "        field_simp [hU₁.ne'] <;> ring\n",
    "        field_simp [hU₁.ne']\n"
  ]
]
```

从匿名源 01 剥 [842,4483)，从匿名源 02 剥 [842,4474)，都精确恢复冻结的 878 B 公布头，Git `ce6bdb92464868decf6198dd75ea8912c8731953`，SHA-256 `99ac2b72b452dc8dc5749533d03660ddc91ba5e4553f57328a274fc4b2bcb5e5`。私验的同体部分分别为 [877,4518) 和 [877,4509)。两份查询共有一个完全相同的 1107 B 尾部，Git `545299251c8d563410891ecf7434b9269d8037a2`，包括完整类型的 #check 和对私有 spectralRatioMeasureReplay、公共 N01、B06 平方公式、B06 spectral_gap 的四个 #print axioms。现有原 17 门冻结输入继续指向 01。若今后采用 02，须另行记录并接受新文件身份；原执行历史不能回填。

## 单目标和严格警告

固定 Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Mathlib/Tactic/FieldSimp.lean:707–715` 在这两处均转换唯一目标，分母证明由内部 discharger 解决；清理步骤能直接关闭反身等式。`FieldSimp/Attr.lean:8` 导入 Mathlib.Init，后者第 36 行导入 UnusedTactic。其第 64–66、125–140、158–162、180–215 行给出判据：选项默认启用；有开启的信息树、当前命令没有错误且能得到 tactic 语法类别时，检查对应源码范围。只有执行后多于一个目标，才把 `<;>` 标为已用。严格模式会把实际发出的警告升为错误。固定 Lean `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` 的 `Lean/Language/Lean.lean:523–526` 显式开启前端信息树。这些条件来自实现，并非 C2 的运行日志。

原 44 行写 S=√(v²+4)>0、P=v+S。展开 β 后是 2(P/2)((1+2v/(2S))/2)=2(P/2)²/S。分母 2 和 S 可消，尚有 P(S+v)=P²；若可进一步约去 P，仍有 S+v=P。加法正规化保留原有顺序，故该余式交给下一行的 ring。原 68 行写 A=1+U>0，左侧乘幂表为 A^(−3)，右侧为 2^0 A^(−3)。2≠0 使指数为零的因子消失，A≠0 允许抽出两边相同的 A^(−3)，剩 1=1，由清理关闭。所核分支为 FieldSimp 第 80–91、343–347、357–371、392–403、440–448、467–497、543–554 和 711 行。候选 02 在第一处单独保留 ring，第二处只保留 field_simp。未关闭 linter，也未补任何数学前提；严格源码及私验仍需真实运行。

## 所控制的同一谱比律

B06 `CriticalEmbedding/NewBatch06/SpectralRatio.lean:24–33,76–77` 将实际正负根比定义为 spectralRatio，并在 d>0 时给平方公式。对 d=4，R(v)=((v+S)/2)²，R′(v)=2β(v)²/S。β(v)(S−v)=2；当 |v|≤U，S−v≤2(1+U)、S≤2(1+U)，故 R′(v)≥(1+U)^(−3)>0。C2 对所有 y∈B 和闭 Icc 的每个 t 取 v(s)=u(y,s)。α>0 与 |deriv v t|≥α 在总化导数下推出真正环境可微，端点亦然。链式法则给出同一字面函数 R∘u 的地板 α/(1+U)³；R 连续与 u 联合可测给其全域可测性。N01 第 72–80 行由此前件对给定 σ=(μ.prod volume).restrict(B×Icc) 得所写的 map 界，未更换观察函数或源测度。

lo>hi 时闭区间为空。lo=hi 时原头仍要求端点环境地板，但单点的 Lebesgue 测度为零。固定 `Mathlib/MeasureTheory/Measure/Prod.lean:224,234` 的矩形公式只要求右边 volume 为 SFinite。即使 μ(B)=∞，退化盒仍因 ∞·0=0 而零测。μ(B)=0 时推前零；μ(B)=∞ 且区间有正长度时，此上界仍控制 Lebesgue 零集，但不给有限密度常数。

若下游使用变化的物理 b(s),d(s)>0，归一化 u(s)=2b(s)/√d(s) 才把原 ratio 对到本合同。导数传递须同一点环境芽内的同一函数，且 u′=(2db′−bd′)/(d√d)。仅有中心值相等或中心 b′ 非零不能给整窗地板。若原 f 的地板已经独立得到，最终推前值可另外以同一 σ 的 AE 等式转移。这项外部几何义务不因两行 tactic 调整而改变。
