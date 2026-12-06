# T25：同一参数的正则零点

## 阶段一状态与归属

本文件冻结一个纯欧氏模型叶，登记为 [Issue #1 / 7453733453](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7453733453)。准备时主线为 `619dcf6f9a936f32c7994b262266af2cfe5f66a8`，完整572条评论的有序 `[id,body]` 摘要为 `7168b543829767a35868296e918e0c383a249ebcb83b7dad388441dbd6945666`。这是阶段一快照：T25尚无证明正文、规范Lean文件或原生验证。

所有改动仅位于 `CriticalEmbedding/NewBatch10/`。规范路径固定为 `FirstJetRegularZeros.lean` 和 `FirstJetRegularZerosChecks.lean`。唯一公开声明为 `CriticalEmbedding.NewBatch10.ae_surjective_fderiv_at_zero_of_firstJet_submersion`；局部辅助使用 have/let，无新结构、私有具名辅助、具名检查或额外导出。检查文件只含下述两个匿名消费者。

原 Reference #2 的 [7415607827](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415607827) 保有真实法丛、同一有限全局族、共同材料图、相对端区、零流形与后续几何。已完整保留 B01 在619dcf6f新增的8件110857B文档；其 [第二张图商秩计算](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-set-review-04/HANDOFF.md#L93) 仍需原有路线。固定第一张图时，参数通常不能任意改变第一张图的材料导数；不能把本叶的完整一阶满射假设自动用于该差映射。

## 冻结的公共签名

以下精确头为832B、16行、无末尾LF，Git `1a305e91f80d8d837f04f9147d2e1f0ddae7a0b6`，SHA256 `203cb2038af00b8f5b000f4b80efaef060292841be763512ad982cd090396040`。六个调用者实例仅为X和F各自的赋范实线性空间与有限维性。它使用同一个实际f、实际材料fderiv、实际参数fderiv和同一个joint开集S。

```lean
theorem ae_surjective_fderiv_at_zero_of_firstJet_submersion
    {p : ℕ} {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (S : Set ((Fin p → ℝ) × X)) (hS : IsOpen S)
    (f : (Fin p → ℝ) → X → F)
    (hJ : ContDiffOn ℝ ∞
      (fun z : (Fin p → ℝ) × X ↦
        (f z.1 z.2, fderiv ℝ (f z.1) z.2)) S)
    (hsur : ∀ (a : Fin p → ℝ) (x : X), (a, x) ∈ S →
      f a x = 0 → ¬ Function.Surjective (fderiv ℝ (f a) x) →
      Function.Surjective (fderiv ℝ (fun b : Fin p → ℝ ↦
        (f b x, fderiv ℝ (f b) x)) a)) :
    ∀ᵐ a : (Fin p → ℝ) ∂MeasureTheory.volume,
      ∀ x : X, (a, x) ∈ S → f a x = 0 →
        Function.Surjective (fderiv ℝ (f a) x)
```

允许p=0、零材料空间、零目标空间、空S；不另设正秩、维数比较、内积、完备性、可定向性、紧性或坏集合可测性。有限维性会在证明内部提供所需的连续对偶、第二可数性和实际维数等式。hsur只在真实坏零点使用，是真实导数的满射条件，不是零测或横截结论的别名。

此完整一阶满射是本证明使用的充分条件。经典只从值层满射出发的参数横截可能需要更一般的Sard定理，不在这里伪装成已完成依赖。对于相对族，若固定端区已无坏零，则hsur在那里为空条件；仍须原owner证明端区确实保持正则。

## 导入与模块边界

两个固定globalEmbedding源都是legacy模块。沿用已验收T18的普通导入模式，不添加 `module`、`public import` 或为绕过警告设置关闭选项。生产者冻结三个普通入口：

```lean
import GlobalEmbedding.Paper.AvoidanceEuclideanLocalNull
import GlobalEmbedding.Paper.AvoidanceCountableLocalNull
import Mathlib.LinearAlgebra.Dual.Lemmas
```

检查者只普通 `import CriticalEmbedding.NewBatch10.FirstJetRegularZeros`。生产者不依赖任何未编T19–T24文本；将来这些模型引理可以提供实际hsur，但不参与T25本身的证明依赖。所列三个入口用途明确，本文件不宣称它们是绝对最小的传递导入集合。

现有lakefile已接入Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` 与globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`；Lean为4.35.0。没有新依赖、Lake或公共入口变更。上游局部零测声明的前提是纯有限维欧氏分析，不要求平行化；没有调用平行化主定理替代本项目Theorem 1。

## 八个可独立复核的局部目标

| 叶 | 依赖 | 目标与已有接口 |
|---|---|---|
| RZ0 | — | Fix P=Fin p→ℝ, Λ=F→L[ℝ]ℝ, Y=(P×X)×Λ, W=Prod.fst⁻¹'S, α(w)=w.1.1 and one basis b=Module.finBasis ℝ F. 复用：finite-dimensional products; basis and finite index; IsOpen.preimage。 |
| RZ1 | RZ0 | For each actual bad zero (a,x), find j and λ with λ.comp (fderiv ℝ (f a) x)=0 and λ(b j)=1. Obtain b j outside the actual range; separate the range and normalize. 复用：Module.Basis.span_eq; Submodule.exists_dual_map_eq_bot_of_notMem; LinearMap.toContinuousLinearMap。 |
| RZ2 | RZ0 | Define H_j(w)=((J(w.1).1, w.2.comp J(w.1).2), w.2(b j)-1) and R_j={w | actual bad zero at w.1 ∧ H_j(w)=0}; show H_j and α smooth on the same W. 复用：ContDiffOn.comp; ContDiffOn.clm_comp; ContDiffOn.clm_apply; ContDiffOn.prodMk。 |
| RZ3 | RZ2 | At w=((a,x),λ)∈R_j, compute the actual DH_j on ((δa,0),μ): ((u,λ.comp K+μ.comp D),μ(b j)), where (u,K)=D_a J(a,x) δa. Identify the frozen slice derivative using actual joint differentiability on the open S. 复用：hasFDerivAt_prodMk_left; HasFDerivAt.comp; HasFDerivAt.clm_comp; HasFDerivAt.clm_apply。 |
| RZ4 | RZ1, RZ3 | For arbitrary ((v,ℓ),t), set μ=t•λ and K=ℓ.smulRight (b j); use the original hsur to obtain δa with D_aJ δa=(v,K). Deduce full joint DH_j is onto. 复用：ContinuousLinearMap.smulRight; map_smul; Function.Surjective。 |
| RZ5 | RZ4 | Use actual range=top and finite dimensions to establish dim Y < p+dim(range DH_j), namely p+d+r < p+(r+d+1). 复用：LinearMap.range_eq_top; Module.finrank_prod; Module.finrank_fin_fun; Subspace.dual_finrank_eq; LinearEquiv.finrank_eq。 |
| RZ6 | RZ2, RZ5 | For each fixed finite j obtain local null images around all points of the whole R_j, then use second countability to prove volume(α '' R_j)=0. 复用：GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null; GlobalEmbedding.Paper.avoidance_image_null_of_locally_null; measure_mono_null。 |
| RZ7 | RZ1, RZ6 | Contain the set of bad parameters in the finite union of α '' R_j, take outer-measure zero and convert to a.e. a followed by all x in the original joint S. 复用：measure_iUnion_null; measure_mono_null; measure_eq_zero_iff_ae_notMem。 |

这里的局部编号服务于这一个公开定理，不是额外公开声明。RZ1先构造归一化见证；RZ2的相关集R_j显式保留实际坏零条件，因此RZ4调用的正是原hsur。无需把所有H_j零点先反向分类为坏零。

### 实际导数与维数

令 `D=fderiv ℝ (f a) x`，`J(a,x)=(f a x,D)`。在归一化见证λ下，对同一个实际方程
$$
H_j((a,x),λ)=((f_a(x),λ\circ D_x f_a),λ(b_j)-1)
$$
求导。若实际参数方向δa的完整一阶变化为(u,K)，则
$$
DH_j((δa,0),μ)=((u,λ\circ K+μ\circ D),μ(b_j)).
$$
给定任意目标((v,ℓ),t)，取 `μ=t • λ`，`K=ℓ.smulRight (b j)`，再用同一hsur选δa。λ∘D=0及λ(b_j)=1同时支付三个分量。归一化槽由μ提供；仅参数微分DH_j通常不能满射到整个增广靶。

增广源维数为p+d+r，方程靶维数为r+d+1。完整DH_j满射后，实际秩门严格为p+d+r < p+(r+d+1)。先对每个完整R_j作局部到整体的零测投影，再对有限个j取并；不对不可数个λ取零测并，也不对所有材料点交换AE量词。

反例边界：对 `f(a,x)=(x-a)^2`，每个固定x只有一个坏参数a=x，而每个a都有退化零点x=a。逐点AE并不提供共同参数；本例在坏零处也不满足完整一阶参数满射。

## 复用来源

直接使用固定上游 [avoidance_euclidean_local_projection_null](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/AvoidanceEuclideanLocalNull.lean#L27) 和 [avoidance_image_null_of_locally_null](https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Foundations/GlobalEmbedding/Paper/AvoidanceCountableLocalNull.lean#L21)。前者给高秩真实方程的局部零测像，后者对任意相关集用第二可数性作可数局部覆盖；不要求相关集或其像可测。

Mathlib的 [exists_dual_map_eq_bot_of_notMem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L353) 直接分离实际导数像和一个遗漏的基向量。实向量空间商的Projective实例是标准代数实例。有限维使该代数泛函连续；缩放其非零基值得到归一化见证。没有新建可假设的“余核供给”类。

`ContDiffOn.clm_comp/clm_apply`、`HasFDerivAt.clm_comp` 与切片链式法则保留真实乘积导数；`LinearMap.toContinuousLinearMap` 是代数到连续线性映射的实际线性等价，配合 `Subspace.dual_finrank_eq` 给连续对偶同维。具体文件字节、Git、SHA256、行号和历史证据在相邻reuse JSON中。

root此次选择35个完整源/回执/控制输入，共864883B：Mathlib14件367896B、固定globalEmbedding4件14393B、当前项目16件220118B、论文262476B。它们是选定证明见证，不是完整传递导入闭包。definition角色早先189份项目+10份上游与proof角色238份项目查重范围会相互重叠，另作审查证据，不与root数量相加。

Foundations已有 [ReuseInventory.md](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/619dcf6f9a936f32c7994b262266af2cfe5f66a8/CriticalEmbedding/Foundations/Phase1/ReuseInventory.md) 对齐局部Janet–Cartan、平行化与SphereEversion资产、版本、许可和历史验证。本叶继续直接接入已有两项依赖，并消费其中具体纯分析接口。局部嵌入、平行化目标和球面翻转均不被冒充任意闭流形的临界维 prescribed-metric 定理。

## 两个匿名调用检查

### C1：真实仿射族与共同joint开域

```lean
example (S : Set ((Fin 2 → ℝ) × ℝ)) (hS : IsOpen S) :
    ∀ᵐ a : (Fin 2 → ℝ) ∂MeasureTheory.volume,
      ∀ x : ℝ, (a, x) ∈ S → a 0 + a 1 * x = 0 → a 1 ≠ 0
```

Use f(a,x)=a0+a1*x. Prove its actual material derivative is a1•id and its actual parameter first-jet derivative is onto by the preimage h0=u-x*D(1), h1=D(1). Apply the proposed public theorem and derive nonzero slope from surjectivity.

### C2：零参数和零模型

```lean
example :
    ∀ᵐ a : (Fin 0 → ℝ) ∂MeasureTheory.volume,
      ∀ x : (Fin 0 → ℝ),
        Function.Surjective (fderiv ℝ (fun _ : Fin 0 → ℝ ↦ (0 : Fin 0 → ℝ)) x)
```

Apply the proposed theorem with p=0, X=F=Fin 0→ℝ, S=univ and f=0. Use the subsingleton target only to discharge the impossible bad-zero premise, then specialize the returned theorem conclusion. Do not bypass the new theorem by proving the final AE statement directly.

两例必须实际调用本公开定理。源中只增加匿名 `example`，不将它们计作公开数学名字。生产者与检查者均查询唯一公开定理的公理；检查者另打印完整类型，以检出额外类、异常量词或隐藏前提。

## 阶段门与原生验证

阶段一包必须先由root和独审在实际发布后分别读取新main、父子commit、完整父子树和全部正文。只有这两次真实post读回完成，root才授权证明体。代码模式或静态源码审查不能充作Lean编译。

原运行环境恢复后，先读取T18发布后R3的原session/receipt/log/对象；当前结果UNKNOWN，不以丢失进程号猜测成败。恢复还须把真实最新main的必要文件材料化，保留本地既有工作。root是唯一编译者，使用原共享锁 `/workspace/shared/critical-lean-build.lock` 和单进程严格命令 `-j 1 -DwarningAsError=true`。不新建或借用执行环境，不开启定时恢复。

待执行顺序为：依赖目标的Lake构建；生产者严格Lean生成其olean；只导入生产者的检查文件严格Lean；检查完整类型及 `#print axioms`；范围明确的本窗联合Lake。当前快照42个本窗规范模块，加T25两模块和CriticalEmbedding入口共45个目标；若主线先增加模块，应重新列出实际范围。此项是局部整合门，最终Theorem 1仍须全依赖端到端的实际全仓构建与公理审计。

源与日志须逐项保留命令、时间、exit、源hash、对象与原始输出。不得以预期输出代替运行，也不得隐藏失败轮次或通过弱化签名绕过门。标准Lean公理允许propext、Classical.choice、Quot.sound及其子集，禁止sorryAx和自定义axiom。只有全部实际门通过才可提升规范Lean文件并增加验收名字。

最近恢复检查为2026-12-06 07:24:57 UTC：原pwd在创建进程前HTTP502，旧session84598无可恢复结果。T25原生命令0；T18 R3 UNKNOWN；T19–T24八份未编文本仍不计验收。B10累计98个不同公开名字、最近联合96、旧聚合91均保持，Theorem 1 OPEN。

## 三直属分工与后续

definitions_bridge核对定义、固定导入及已有API；theorem_proof在阶段门后实现这一个声明及两匿名消费者；independent_audit独立检查实际源码、假设、导数、维数、量词与真实日志。root独占发布与编译，只在最新main上expected_sha、force=false上传并完整读回。无新团队、孙代理、分支、强推、定时或自动唤醒。

本阶段包携带的是此前48773311交接发布的真实post票：root2834B（07:15:28）与独审1022B（07:15:10）。它们不是本阶段包的发布后票。本包实际post证据须在本包CAS成功以后才产生。建图、静审、离线档案或发布本身均不作为任务停止点。
