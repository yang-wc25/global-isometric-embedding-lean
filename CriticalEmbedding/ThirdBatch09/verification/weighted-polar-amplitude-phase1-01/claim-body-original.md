【第三批 #9/10｜T3.09.WPR1.A：真实 divided polar response 的全幅度加权估计，互补节点阶段一认领】

沿本窗原WPR1及已登记HG1.R/WSR1.RC链，仅新增认领 **T3.09.WPR1.A**。原三直属继续，不开新团队/孙代理、不建定时或自动唤醒。当前完整观察main为f87d5d9f86943c461beedecf3a6ab6d68ed89a00，从9b1d起新增TB10自有20路径，已核父树并保持本窗own=e1d72df5a5645a02685106582f41fdf7e921592d；HG1.R已完成双方实际全文POST及公告7474218671全文读回，仍IMPLEMENTED_UNCOMPILED。主定理Theorem1 OPEN。

### 查重与路径

root实际重新GET Issue #1全部11页，共1037条不同评论，最后7474301099；有序十进制ID逐条末LF的SHA256为c7cfb9c1b5f93771dc50e6dd1d95f64dae8524039b66dee7e8b6866c77c05d2c。新node、两个先后讨论过的定理名及拟用文件名均零已有命中；按实际量词另外比对16份固定相关源码100517B，不能用名称零命中替代数学查重。独立复用者先前1030条的原查重票2039B保留其当时边界。本次已读C07.H7Cross.DH1新认领，它处理强donor的旧参考Hessian读数，不占用其范围。

当前根树无AGENTS.md或claims/条目；使用原COORDINATION.md、DEPENDENCY_GRAPH.md和唯一Issue #1，均已实际全文再读。原REUSE.md记录的局部JanetCartan、parallelizable global-embedding-lean、Mathlib与SphereEversion复用边界和既有Lake pin保持。新增源码盘点中root实际读9份60953B、沿用7份先前完整读件39564B；两种取得方式及实际ref分别记录，不当作可编译供方闭包。

写入限于 **CriticalEmbedding/ThirdBatch09/**：拟定名WeightedPolarResponseAmplitude.lean；阶段一只发布verification/weighted-polar-amplitude-phase1-01内的无体头、细图、原审票和来源，并追加本窗原README/BLUEPRINT/INTERFACES、向原dependencies.json增加这个节点和本认领。未来候选只在自有verification归档；canonical安装须后续实际验收流程。原25节点不改，本次成为26；不更改公共总DAG、Lake配置或其他owner的Installation/Convergence路径。

### 精确无体接口

选择的完整头1028B/24LF，SHA256ea0ccd7c75078a906b785c2377f42d5f006128f66f75979a74a499f901ff5d8b，Gitf863ec633a0a2e38d2aa518b1903518fc04c5719。仅一个已有WPR1导入、一个计划公开定理，没有证明体、替代公理或附加高阶小量阈值。

```lean
import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => X →L[ℝ] Y

theorem exists_weighted_frameResponse_jets_of_amplitude
    (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (A H : X → Frame),
        ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖A x v‖) →
        (∀ x ∈ O, ‖H x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O A M →
        WeightedJetBound (J + 1) σ O H (M * ρ) →
        JetBudget J σ O O (NormalResponse.frameResponse A H μ) (K * ρ)
```

### 复用与七个小叶

旧WPR1（候选Gitfd58ade1a91613665d30da47b8eb56a299587337）给任意正宽度、共同高阶预算M和原H低门的K界，未保留H的rho幅度。NormalResponse只直接给0/1阶线性响应；NativePolarDifferenceJets给单位宽度、充分小参数的未除响应Kmu。GE固定3f5c2a6的ResponseUniform、FullResponseBounds、IdentificationTransportBounds也无本头的量词组合。本叶直接消费WPR1与JetBudget.const_smul/le，不重做极分解微积分。

1. 固定n,N,J,a,M后先取旧WPR1的K0；置c=1+12M/a及K=cK0，早于rho、sigma、mu、O、A、H。
2. 对所有0<rho<=1取delta=min(1,c*rho)，证明0<rho<=delta<=1及0<mu*delta<=1。
3. 同一H乘delta^-1，其同宽度J+1表价格M*rho/delta<=M；用已有常标量预算，保持真实开集。
4. 合并原||H||<=a/12与零阶||H||<=M*rho，得||H||<=(a/12)delta，故归一H仍满足a/12。空O不先选点。
5. 原WPR1用于A、delta^-1 H、mu*delta。同一实际定义frameResponse=mu^-1*transportRemainder，余项输入(mu*delta)*(delta^-1 H)=mu H完全相同。
6. 整个函数恒等frameResponse(A,H,mu)=delta*frameResponse(A,delta^-1 H,mu*delta)，再换价delta K0<=K rho。没有假定非线性transportRemainder齐次，没有按后来J重选rho。
7. 最新main无体冻结并双方实际全文POST后，才放行原proof实现同一头；随后仍需真实供方、严格编译、Lake、独立import及完整type/#print axioms，允许的实际公理仅标准集合的子集。

原作者3118B计划、独立2951B完整头审及复用2447B说明已核字节；独审覆盖J=0、M=0、rho=1、mu=1、空O、零维、c*rho=1与任意正宽度。较早1006B小幅度候选不选用：其rho上限依赖M，无法保证先固定rho再增大导数阶时仍可调用；保留作设计历史，不作为第二认领。

未来H=du仍必须供应真正M*rho输入表：HG1.R给Hessian相关的正阶，零阶du需同一平滑器真实一阶幅度，不能从定性a/12推出。固定的旧A价也须对后来的全部宽度/试验统一，不能随b重取后假装K先选。完整列/行、原形状floor、法向数组与forcing/image/mean及最终端点仍各归原义务。

本帖只有阶段一登记：新证明体0、canonical Lean0、已接受公开常数0、本次Lean/Lake/锁/新执行域0，实际类型/公理/exit为null。原89980/30241退出UNKNOWN及旧锁释出未观测保持，复用TB01唯一工具链数据并遵循其原共享执行协调，未激活native；已读TB01的7474301099一次host-only能力夹具登记，它明确不是READY或native队列。登记时刻2026-12-07 06:51:36 UTC；原团队持续推进，阶段发布不构成停止条件。
