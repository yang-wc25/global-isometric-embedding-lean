# combined02 首编前的四处局部修补预案

输入 `combined02.lean.txt` 为 17136B，Git `6a7c79a540c7e3468ebcfbdf02f818d9deea3288`，SHA-256 `ec44530596a7d46244dc1d45db1b5776a2ba96df7f9af7d075ca55d0bfd40e4f`。以下路径相对于 mathlib4 固定提交 `56a005855ea17e0b0958f73ec801ae140b0a1679` 的 `Mathlib/`。依据是已读取的候选行和所列 API 定义；四处均未发现确定错误。首次严格编译沿用原字，备选仅供命中相应实际诊断时取用。

| 位置 | 对应诊断与最小等价替换 | 固定来源 |
| --- | --- | --- |
| L213 | 若 `hinv.comp` 基点或内函数推断失败，取 `hp : e x = (h x, k0) := phi.toOpenPartialHomeomorph_apply x`，用 hp 将 hinv 搬到该对，再给 `.comp (f := fun k : d.ker => (h x, k)) k0 hslice`。若仅 g 的函数形状未约化，先用 `funext (fun k => phi.implicitFunction_apply (x := h x) (y := k))` 明写同一 g 的函数等式。 | `Analysis/Calculus/Implicit.lean:159–176,321–331`（Git `6c2c4a59ebd7f881cda286d6ee9091e25811c678`）；`Analysis/Calculus/ContDiff/Comp.lean:223–225`。 |
| L240 | 若 b 的强制转换或导数复合推断失败，分别给 `hb : HasFDerivAt (fun z : ScalarLine => b z) b.toContinuousLinearMap t` 和 `hg' : HasFDerivAt g (fderiv Real g (b t)) (b t)`；以 `HasFDerivAt.comp (f := fun z : ScalarLine => b z) (g := g) t hg' hb` 完成本地 hgb。 | `Analysis/Calculus/FDeriv/Comp.lean:41,105–107`、`FDeriv/Linear.lean:57`、`ContDiff/Defs.lean:1009`（末两路径同在 `Analysis/Calculus` 下）。 |
| L246 | 若 `rw` 未匹配 finrank 或 det，保留 L245 的线性映射目标，直接 `exact LinearMap.det_zero' (Pi.basisFun Real (Fin 1))`；该基的索引有限且非空。 | `LinearAlgebra/Determinant.lean:261–273`（Git `e03c49acb2606f1fdea96b02297efce79c179690`）、`LinearAlgebra/StdBasis.lean:116–122`（Git `722628b861724db2dc16640f8d68e1acc98dfd0c`，在原闭包内）、`Topology/Algebra/Module/Determinant.lean:23`。 |
| L288 | 若仅报一项 unused simp，只删该项。若是推断失败，给 `HasFDerivAt.clm_apply (c := fderiv Real f) (u := fun _ : E => a 1) hdC.differentiableAt_one.hasFDerivAt hav` 一个显式中间结论，其导数为 `(fderiv Real f x).comp (0 : RCLM E E) + (fderiv Real (fderiv Real f) x).flip (a 1)`；随后在该结论中重写 `ContinuousLinearMap.comp_zero`、`zero_add`。第二槽保持 a 1，第一槽方向为 a 0。 | `Analysis/Calculus/FDeriv/CompCLM.lean:114–117`（Git `6c8da1e83ab3c16724395d878ad1cfb8d1c2d2f0`）、`Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:514`、`Analysis/Normed/Operator/Bilinear.lean:197`、`Analysis/Calculus/ContDiff/FTaylorSeries.lean:949`。 |

状态为 `SOURCE_ONLY_UNCOMPILED`。L213、L240、L246、L288 的原写法及备选均无实际编译结果；七个私有声明、前提及冻结文件保持原样。本票只保存先前审查，没有额外测试、查询输出、锁操作或验收。
