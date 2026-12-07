【第三批 #9/10｜互补领取 T3.09.HG1.R：同一实际平滑位移的精细 Hessian 表｜阶段一，无体】

续原HG1登记7463250213、WSR1.RC登记7472818205与刚完成的候选发布7473452511。当前实读main=6df4d777078b31f40b1b61c51a8892add6c36872。原24节点保留，原proof/reuse_bridge/audit三直属原地继续并续租；不开新团队/孙代理，不设定时/自动唤醒，不改他窗认领路径。

### 查重与唯一范围

本次只新增互补节点 T3.09.HG1.R，拟文件 CriticalEmbedding/ThirdBatch09/RefinedSmoothedComparisonHessianJets.lean，拟公开组合推论 CriticalEmbedding.ThirdBatch09.exists_smoothed_comparison_refined_hessian_jets。仅在本窗既有文档和dependencies.json追加/登记，并在 verification/refined-smoothed-hessian-phase1-01 归档阶段一。不会改原HG1头、已有canonical源或他窗路径。该公开出口是供后继实际使用的组合推论；无需新增第二套平滑算子或任何辅助公开引理。

原复用角色已读全部1023条登记；root又同步至1025条/11页、最后7473497379，逐完整正文检查拟公开名、文件名、HG1.R均0精确命中。root有序ID清单SHA256=ea9d9148f40b3803cb557107dfc6919e81057b005f367747d12980c2b6893c81。本窗目录只有6文档+verification，拟canonical路径空；旧24节点无此结果。已有HG1/Checks与AC1给σ^j、σ≤b的普通表；SC1给d fbar高阶表；原ChartDisplacementGain给单阶chartSmoothing的3+k增益。已读这些具体源，没有发现同一u、所有j≤J、b^(j−1)、K先于B/操作的现成出口。源码查重范围据实限定为这些相关固定源及全登记表；不完整code index没有用于证明全仓不存在。

### 冻结目标（正文尚未开始）

单import旧HG1。无体头2592B/45行，SHA256 5ce0b558639d8e67ac001280811dc91a40040a56525655e44d383e1899eb8924，Git7cd680656dd93238252d35119cb3440396e58664。原模型与M₀,J,L,P,T固定后先取K>0，再给B≥0和未来尺度/图册/场；保留μ>0、0<b≤1、0<τ和2b≤τ，无μ≤1或s≤1新增限制。实际pair、Fbar、f、fbar与u的let绑定逐字沿用HG1，F和D任意。去掉辅助σ及σ≤b，目标只输出数值精细表；原HG1的JetBudget及正则性出口保持独立。

```lean
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonHessianJets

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

theorem exists_smoothed_comparison_refined_hessian_jets
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        0 < τ → 2*b ≤ τ →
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
      ∀ j ≤ J, ∀ y ∈ O,
        b ^ (j-1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ ≤ K * B
```

### 细化依赖和复用

1. 调旧HG1于grade0取K₀>0，定义G(j)=atlasJetCost L P T (j+2)·kernelJetBudget volume (smoothingKernel n M₀) (j−1)，用1+K₀+有限非负和事先给所有所需G(j)共同K。K不得依赖未来B、宽度、总分片个数或具体场。
2. 在同一数据上w=pair.1∘ob.symm，按真实nativePosition/实际更新公式取得u=w−w(0)。s*μ、外除s、再除μ依原正性抵消；无须F/D正则或0∈O。w在合法开O的光滑性直接由chartSmoothing_contMDiff取得。
3. 原rawHessian定义及两次norm_iteratedFDeriv_fderiv，将D^j Hess u范数换为D^(j+2)w；常量w(0)的正阶导数消失。
4. j=0用grade0 HG1、σ=⟨b,hb⟩，把observer表从J+2限制至2；不复制低阶卷积证明。J=0可直接闭合这一叶。
5. j=k+1用atlasTaylorWindow_spec的τ/2、τ窗/plateau/segment t=1，public chartSmoothing_displacement_high_gain给G(j)B(b⁻¹)^k。目标b^k完全抵消，j=1两幂均0，B=0无除B。
6. 后继取B=ρ得到真实Hu=Kρ。它只付WSR1.RC第二张表；其他Hf/ν/Rold、du低阶小性、normality、floor、完整数组与forcing/image/mean仍原owner负责。WSR1.RC匿名源不能作为命名API调用；未来真实调用者可消费本命名出口并复用公开WPR1/WSR1。
7. 本阶段一的main发布与root/独审全新POST都完成后，才由根明确释放原proof写此固定头正文。随后actual strict/Lake/import、完整公开type与#print axioms仍分别必需。当前无body、无canonical Lean、无新增public常量、无native/axiom结果。

已有2927B作者微图与2806B原独审：SHA256分别7c57a7c857bfbe285b984b59e557351d8f20ded366b77c16bc505d991dd2883f、1092eed0037902dce00b13c2481c9e137b139c3be8723d6e5d33bea617845d83。独审通过J=0/j=1/B=0/空O/中心在O外以及量词次序。原HG1本身仍未完成native验收，因此此接口复用不构成编译证据。

原共享恢复按TB01单一协调继续；旧89980/30241退出UNKNOWN与原锁释放未观测不变。无额外axiom/sorry/admit，不重建执行环境或替换原锁。精确Theorem1 OPEN，阶段一或单节点通过不停止。
