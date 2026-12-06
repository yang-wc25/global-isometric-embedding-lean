# 第三批 C02-H2 · 同一实际映射的 H2 收缩初始度量余量

主线 `22fcd03a065211a384c9747eb23875d787b5e384`；固定 TeX `60a95780c6dbbfca98a43b67b6837965cf17ff1d`、blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`，行 303–310。已读共享协调五件、对应原论文、Issue 601 条认领数据以及实际相关 Lean 源。本页记录提议和准确的局部声明头。尚未产生原生编译及公理收据。

原 #2 的 7415607827、7424633656 保留 Reference/R01–04 和 L54/L55 主节点；已有 `Reference.heightExists_of_compact`（HeightExistence blob `ef5f794c157b91e98190574eacbd6f6c70e4060a`）已给 2n+1 高度。早期 CONTINUATION.md 中尚待构造此高度的说法由此更新。原 #2 的横向浸入、正平方字典与 H1 的有限迭代仍在其原路径。B02 的 7440967770（OD1–4）、7441480206、7442193406、7442018865、7442133515、7443029171（HB 系列）处理给定稳定输入后的遗漏方向及浸入消费。B10 7441122911 让回正交消去，持续一般非等距输入 T5–7。7443222651 的 T8 为真实稳定法截面表示，7450894352 的一阶交接、7458317295 的 T19–27 原生收据与 B01 7453710252、7454449945 的 L14–29 交接均保留。601条可见数据及实际路径中未见这条具体 H2 初值估计的单独认领或同签名公开 Lean 实现。新候选只是原组 L54/L55 的可复用输入边。

`CriticalEmbedding.Reference.Draft.Metric` 与 `Draft.approximationContract`（InterfaceDraft blob `f87322759b8bb5121523bdc574a8dde7fd214a33`）明确给出任意光滑度量和独立比较度量。原 `CriticalEmbedding.Reference.mvfderiv_const_scale` 在物理映射 Fhat 上计算常数缩放导数。用同文件的 `Reference.exists_metric_for_debit` 从独立光滑对称 H 构造真实 t 满足 t.inner = g'.inner − H。文件 `MetricReserve.lean` 的 blob 为 `81ee08351a824f6ddd8560ce6438ad4c61de2ab9`。其 `exists_scaled_short_immersion` 选粗收缩给半度量余量，未跟踪 A² 的双边量级；`h2_witness_for_smooth_debit` 以完整 approximationContract 为前提。旧 export `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` 的 `GlobalEmbedding.Paper.inducedMetric`、`inducedMetric_apply` 位于 InducedMetric.lean L40/53，同 Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679` 和 Lean 4.35.0。

拟建 `CriticalEmbedding/ThirdBatch02/ContractionReserve/Physical.lean`，唯一公开声明头如下。

```lean
import CriticalEmbedding.Reference.MetricReserve

noncomputable section
open Bundle Manifold
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch02
open CriticalEmbedding.Phase1

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem contracted_horizontal_metric_reserve
    (g' : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (Fhat : M → E (2*n-1))
    (hFhat : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ Fhat)
    {C L A : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 < A)
    (hsmall : (1+C+L)*A^2 ≤ 1/2)
    (hdebit : ∀ x v, |H x v v| ≤ L*A^2*g'.inner x v v)
    (happrox : ∀ x v, |GlobalEmbedding.Paper.inducedMetric
        (I := 𝓘(ℝ, E n)) Fhat x v v - g'.inner x v v| ≤ C*A^2*g'.inner x v v) :
    let K := 1+C+L
    let P : M → E (2*n-1) := fun x => (1-K*A^2) • Fhat x
    let Γ := fun (Q : M → E (2*n-1)) =>
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) Q
    ∃ t : Reference.Draft.Metric n M, t.inner = g'.inner - H ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) P x)) ∧
      (∀ x v w, Γ P x v w = (1-K*A^2)^2 * Γ Fhat x v w) ∧
      ∀ x v, A^2 * g'.inner x v v ≤ t.inner x v v - Γ P x v v ∧
        t.inner x v v - Γ P x v v ≤ (2*K+C+L)*A^2*g'.inner x v v ∧
        g'.inner x v v / 8 ≤ Γ P x v v
```

同一 Fhat 在缩放前、后全双线性 Γ 严格等比。令 p=A²、s=1−Kp、G=g'(v,v)、Q=Γ(Fhat)(v,v)。由 0≤Kp≤1/2 有 1/2≤s≤1，故 1/4≤s²≤1。C p≤Kp 故 Q≥G/2，Γ(P)=s²Q≥G/8。用 1−s²=(2−Kp)Kp 和 |s²(Q−G)|≤C p G、|H(v,v)|≤L p G，可得 pG≤G−H−Γ(P)≤(2K+C+L)p G。非零 v 使 G>0，故同一 P 的实际微分无非零核。各阈值在独立 H、任何 η 前冻结，不依赖点、向量、未来高阶导数。若已有 `Draft.c1Realizes g' f` 和 Γ(Fhat−f)≤(A²)²g'，可从范差和平方差估计推出 C=3 的上游输入。当前仅消费此实际近似，未给 C¹ 平滑化、有限槽、逐槽法向场、同一任意 η 的 H2 实现或最终临界维嵌入。主目标保持任意闭光滑 n 流形、独立 g、同一个光滑嵌入兼保度量 F、欧氏维度 n(n+1)/2；无连通或定向假设。本模块拟独立 strict 编译和 #print axioms；此处未声称通过。

