# C02-VI：主线 L07 的实际开图速度生产者

固定来源：global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d，critical-dimension-prescribed-metric.tex 第81–93行。此文件在证明体之前固定小图及完整类型。当前只提出一个公开定理，尚无其 Lean 源、编译或公理验收。

## 范围与复用

仅新增 ThirdBatch02/ProjectedImmersion/Local.lean、Checks.lean。本叶为原 Reference L07 提供一个真正的单开图生产者，再供原 L12 的同一 2n 维自横截浸入使用。原 Reference 继续拥有全流形实际族、可数图归并、割线、共同矩阵选择以及法丛和 Euler 数；不接管它们。原 B10 的 T26 原字复用。已有 Reference.ae_linear_projection_avoids_family 要求材料维数严格小于目标维数，不能直接处理维数相同的 2n 速度域。这里补的是实际速度族的齐次径向论证，不重证 T26 或一般 Sard。

最新认领复核至 Issue #1 评论7461121340，共650条（前600加最新第7页50条）。原7458317295与7458895074提到割线接T26及原Reference归属；没有此欧氏开图速度机制的独立生产者。登记主线4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca。仍只用原三个直属，根唯一编译和远端写者。

## 完整公开接口

命名空间 CriticalEmbedding.ThirdBatch02，open MeasureTheory，open scoped ContDiff。e 是有限维全体线性映射的坐标等价，不是待证几何对象；下游可用 ofFinrankEq 构造。输出用同一实际 f、同一参数 t 和实际复合映射的 Fréchet 导数。

```lean
theorem ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice
    {p : ℕ} {E F Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : (Fin p → ℝ) ≃L[ℝ] (F →L[ℝ] Y))
    (hY : Module.finrank ℝ Y = 2 * Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    ∀ᵐ t : (Fin p → ℝ) ∂volume, ∀ x ∈ U,
      Function.Injective (fderiv ℝ ((e t) ∘ f) x)
```

## 五步依赖图

1. S=univ×(U×{v | v≠0}) 真开；G(t,x,v)=e t (fderiv ℝ f x v)。从 hf 与 U 开取得实际导数族的联合光滑性。材料维数 dim(E×E)=dim Y。
2. 在S内，Df_xv≠0。SeparatingDual.exists_eq_one 给 ℓ(Df_xv)=1；对任意 y:Y 取纯参数 δt=e.symm(ℓ.smulRight y)。沿参数切片的实际链式导数为 y，得到总微分满射。
3. 直接调用 CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq，得到同一 t 对全部材料零点的微分满射。
4. 若G_t(x,v)=0且v≠0，沿实际竖直切片 w↦(x,w) 的导数给 DG_t(x,v)(0,v)=G_t(x,v)=0。等维满射蕴含单射，与(0,v)≠0矛盾。
5. 由 fderiv_comp 识别 D((e t)∘f)=e t∘Df，输出几乎每个同一投影保持 U 内每一点浸入。

边界：U可空；E/Y可零维；p可零；不新增紧性、可定向、全局框架或非零切向选择。公开结论不要求输入“好投影存在”、AE regularity、核非退化或全局初始浸入。材料总导数满射由真实参数方向生产。

## 分工与验收

proof 仅实现 Local.lean；reuse_bridge 提供固定 Mathlib API 和实际复用连接；independent_audit 仅实现完整头匿名消费者与实际目标维数的投影实例检查。根在原 critical-lean-build.lock 下完成必要的依赖、严格源与消费者编译及精确#print axioms，失败与成功据实记录。只改本窗路径，最新 expected_sha、force=false 提交并完整读回。不会将此单开图结论称作已经构造完整全流形 i 或闭合 Theorem1。

本次聚焦响应主线优先指令；此前 G3 和通用 C¹ 卷积候选未登记、未实现，暂停。原 H2 全同度量误差不能由旧H1序列选一项完成，仍需针对新 debit 的真实有限 primitive 修正；此边界不改原命题。
