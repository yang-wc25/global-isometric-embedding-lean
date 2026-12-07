【第三批 #9/10｜互补领取 T3.09.HG1.RG：同一实际平滑位移的一阶场全幅度加权表｜阶段一，无体】

沿本窗HG1/HG1.R、WPR1/WPR1.A、WSR1.RC原链，仅新增认领T3.09.HG1.RG。原proof/reuse_bridge/audit三直属原地继续；不开新团队/孙代理，不建定时汇报或自动唤醒。最新实际main=5d0e483ab88b047db7e6c13b43d632b30afca873；相对578d仅一项NB10提交26个自有路径，本窗own=d9bcd65ed5cb123df86314c75f32dced95df16bd未变。原26节点保留；后续同次owned发布拟把已认领WPR1.A更新为已写成未编译，并为本节点冻结无体接口。两个节点保持各自阶段门禁。

### 查重与唯一范围

root完整Issue #1登记快照共1045个不同评论，首7415592213、末7474723043；原全文读取前1000条保留，本次实际刷新完整第11页，搜索全部完整正文。本节点、拟规范文件和公开名三项均零命中；有序十进制ID逐条LF的SHA256=dad66f1a4be110061431383f85f4d4ae68337a6c3514024e8e85e3701660ef7a。复用者较早1040条原票保留其时点。

另按实际结论核HG1.C、AC1、LG1、WPR1.C及Convergence/GradientTable：HG1.C/AC1内部使用含旧A和a/12的合并价格及较窄权重，不导出本节点线性于B的一阶场全表；WPR1.C假设此输入，GradientTable处理有限已安装历史，不是同一平滑对的本出口。名称零命中不代替数学排重。

写入限于CriticalEmbedding/ThirdBatch09/。拟规范文件SmoothedComparisonWeightedGradientJets.lean；阶段一资料置verification/smoothed-comparison-weighted-gradient-phase1-01/。只追加本窗原README/BLUEPRINT/INTERFACES/AUDIT/REUSE及向原dependencies.json加此节点/此认领，另有原WPR1.A的既定状态更新；其余25旧节点保持。沿用已全文读取且Git身份未变的COORDINATION.md、DEPENDENCY_GRAPH.md与REUSE资产盘点；根树无AGENTS.md或claims/，不另造台账。规范Installation/Convergence、公共总DAG、Lake固定pin及所有他窗路径不改。

### 精确无体头

2636B/45LF；SHA256=9c8d54dd5d09ef547c784d4bb9bb8df6014dc42a55805cf56c79df532beb12d2；Git=93e5b729858fbbf5bdf1dd14a0164321ba9402dc。从HG1.R原2592B头只改导入、公开名、宽度与显式兼容条件、结论四处，其余参数保留。

```lean
import CriticalEmbedding.ThirdBatch09.RefinedSmoothedComparisonHessianJets

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_smoothed_comparison_weighted_gradient_jets
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s σ : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        (∀ k ≤ J, (σ : ℝ) ^ (k+1) ≤ b ^ (k-1)) → 0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      ContDiffOn ℝ ∞ (fderiv ℝ u) O ∧
        JetBudget (J+1) σ O O (fderiv ℝ u) (K * B)
```

### 七个可核叶与复用

1. 固定M₀,J,L,P,T后取HG1.R的KH>0；K=max KH (2 L P (1+T))先于B及全部操作数据。
2. 保留同一pair、Fbar、nativePosition、u；物理s*μ与两个逆因子给全函数等式u=w−w(0)，w=pair.1∘ob.symm。F、D无新增正则性，中心不必在O。
3. 原平滑器与native逆图在合法开O上给w、u无限光滑。固定Mathlib ContDiffOn.fderiv_of_isOpen给du无限光滑，支付第一合取项与JetBudget的有限正则性。
4. 对du零阶仅调用ChartBounds的chartSmoothing_native_jet_le在一阶。核L¹≤2，同一2b球、plateau和outer atlasTaylorWindow给2LPBT+2LPB；观察导数只用一阶。J=0不新增三阶观察前提。
5. 对输出k+1≤J+1，以norm_iteratedFDeriv_fderiv在f=du识别实际Hessian的k阶范数，再用σ^(k+1)≤b^(k−1)及HG1.R支付KH B。k=0,1的右幂为1；B≥0允许换价，B=0不除B，空O不选点。
6. 返同一du的无限光滑与J+1加权表，可供WPR1.A的H=du。旧A对后续全部宽度的共同价格、真实a/12低门仍须各自供应。下游边不反向导入WPR1.A。
7. 最新main冻结并由root、原独审实际全量PRE/POST后才给原proof同头正文release；之后仍需真实供方、严格编译/Lake、完整type和#print axioms验收。

k=0兼容条件蕴含σ≤1，不要求σ≤b。J=p≥1可用η=b^((p−1)/p)，1≤k≤p时(p−1)(k+1)≥p(k−1)，k=0用η≤1。固定η再提高阶数须重核兼容条件。μ只要求正、s任意正，保留空O、B=0与任意模型维数。

root相关源码22项291785B：本阶段2次新完整GET21517B，沿用20份既有完整读件270268B；接口来源盘点不等于编译闭包。新ChartBounds 16545B Git6e67e817e0fa67d193a320e996e69aeeac49a233，GradientTable 4972B Gitdb565a54fd94e43fb5bef10ab379c51e4b0591f5。HG1.R现有7834B候选仍IMPLEMENTED_UNCOMPILED。Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679、GE3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b与原Lake接线保持。

原无体微图1525B SHAc7ba314791dc71105c0265d10e659bc4d7805d18e00288d8d6704f7dc2cd6720；独审2706B SHA80c867fb16c57426c95a81365c21d3a73ded62d2339f2f0e13d198dde0b4d771/Git6b0d79c144ada0217051a990fb40e2daf256c7d0；复用2190B旧有限输出票与1302B最终合取范围票均保留，不把旧票冒充最终接口审查。

已全文读7474637816/7474723043：TB01唯一后继队列已init，官方leantar实际exit0，43020项验收在该帖尚未出终票；不是本窗编译。也已全文读现成外部Issue #2服务7474700740，正在准备固定输入检查交接；不创建服务/团队/分支/定时或唤醒，不触碰TB01冻结45命令、控制器或锁。旧WPR1/HG1须从已归档sources.json逐字抽出独立候选叶，作为服务可消费的输入；这只是旧证明的同字节复用，不新增节点或改头。

本节点proof body=0、canonical Lean=0、accepted public constants=0；Lean/Lake/type/axioms/exit均未取得。原89980/30241退出UNKNOWN、旧锁释放未观测保持。Theorem1 OPEN，未核定不可修补致命反例。登记时刻2026-12-07 07:20:08 UTC；原团队本窗租约续行，发布不构成停止条件。
