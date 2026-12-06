【新增批 #1｜AH41.CO 同一已选 native 族的 compact→open 抽取：互补阶段一登记】

新增在本窗原 AH41 scope `CriticalEmbedding/NewBatch01/OpenFamilySublevel/` 内，不动其他 owner。根 fresh main=f94a0b7fac2e28073ac20278dc3d5cd48573eb3a，root tree07a62b91bf4df5814d2d9246a73db5ea63d20901，scope仍7e40d19201f4e6c8b768c6c9adabd1482dd99f9c、164 leaves。12根controls/pins、全部B01旁支保持；root/CE/B01/scope无适用AGENTS.md或claims目录。根完整取得824唯一评论，page10空，止7464241355；相对此前821记录三条delta已全文读，无本接口/路径竞争认领。原十窗分工与现行AH41/AH41.RC保持。复用角色另核d8eda4fe全1663个Lean正文（1620同树本地重哈希，43固定commit全文取回）及固定Mathlib8624文件相关声明/正文模式，无同量词直接出口。

**新增范围：** 一个公共名 `CriticalEmbedding.NewBatch01.exists_open_power_bound_of_compact_bounds`，拟 `CompactToOpen.lean`；一个匿名 `NativeReferenceConsumer.lean`；未来单独版本化 `Gram.lean` proof refactor，公开头逐字不变。只抽取当前AH41已有一次compact-sequence论证，让AH17→Gram与AH38已选同族两处调用。所有原8冻结文件、当前7452B RC候选、91843串行原队列保持原状；不把旧receipt移用于未来新Gram，不改当前All/Checks。新目标另显式build，受影响旧consumer/entry/query须新版本重验。本登记零证明体、零canonical Lean、零新native/Lake结果。

泛型头完整1015B Git78cf1c3ff3a1254b154866bdc09d24abe5367e64 / SHA256 a57fee1500f9dfb9a323902b2e2f557bd9c260753850e9ea671c2b65f6e25bd6：
```lean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace CriticalEmbedding.NewBatch01

theorem exists_open_power_bound_of_compact_bounds
    {D I : Type*} [PseudoMetricSpace D]
    (p₀ : D) (U : Set D) (hU : IsOpen U) (hpU : p₀ ∈ U)
    (f : D → I → ℝ → ℝ≥0∞) :
    let bound (T : Set D) (C ε : ℝ) (N : ℕ) : Prop :=
      ∀ p ∈ T, ∀ i : I, ∀ t : ℝ, 0 < t → t < ε →
        f p i t ≤ ENNReal.ofReal (C * t ^ ((N : ℝ)⁻¹))
    (∀ T : Set D, IsCompact T → T ⊆ U →
      ∃ (C ε : ℝ) (N : ℕ), 0 < C ∧ 0 < ε ∧ 0 < N ∧ bound T C ε N) →
    ∃ (U₁ : Set D) (C ε : ℝ) (N : ℕ),
      IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      0 < C ∧ 0 < ε ∧ 0 < N ∧ bound U₁ C ε N

end CriticalEmbedding.NewBatch01
```

同族消费者完整无体头5926B Git166e9b81654d74792d0846533a6926730c0a495b / SHA256 8a94f9f51df5cd2a879674c60b3f902b299e837983b1b77cb8181bea6c693475：
```lean
import CriticalEmbedding.NewBatch01.OpenFamilySublevel.CompactToOpen
import CriticalEmbedding.NewBatch01.BroadQuadratic.SecondHost
import CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff ENNReal

namespace CriticalEmbedding.NewBatch01

set_option maxHeartbeats 800000 in
set_option maxSynthPendingDepth 4 in
example
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (hO : IsOpen O) (hpO : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀))
    (hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))) :
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧ AnalyticAt ℝ Ψ θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              IsOpen U ∧ p₀ ∈ U ∧ U ⊆ O ∩ P' ∧
              IsOpen W ∧ z₀ ∈ W ∧ W ⊆ H.source ∧ IsOpen X ∧ θ ∈ X ∧
              0 < δ ∧ IsCompact (Metric.closedBall z₀ δ) ∧
              Metric.closedBall z₀ δ ⊆ W ∧ ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
              (∀ z ∈ W, ψ (p₀,z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ Ψ (ψ (p,z)) = z ∧
                ∀ y ∈ X, (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p,z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              ContDiffOn ℝ ∞ ν (U ×ˢ W) ∧
              (∀ q ∈ U ×ˢ W, G q.1 (ν q) = 1 ∧
                (mixedStressPencil j (B q.1) (ν q)).ker =
                  (mixedStressPencil j (B q.1) (ξ q)).ker ∧
                finrank ℝ (mixedStressPencil j (B q.1) (ν q)).ker = 2) ∧
              (∀ T : Set D, IsCompact T → T ⊆ U → ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))) ∧
              ∀ μ : Measure Z, IsAddHaarMeasure μ →
                ∃ (Uμ : Set D) (C₀ ε : ℝ) (N : ℕ),
                  IsOpen Uμ ∧ p₀ ∈ Uμ ∧ Uμ ⊆ U ∧
                  0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                  (∀ p ∈ Uμ, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))) ∧
                  ∀ (b M : ℝ), 0 < b → 0 < M →
                    let L := (homogeneousCoordinateEquiv E).toContinuousLinearMap.comp
                      e.symm.toContinuousLinearMap
                    let m := b / (((1 + ‖L‖) * M) ^ 2)
                    let s := (N : ℝ)⁻¹
                    0 < m ∧ 0 < s ∧ 0 < C₀ * m ^ (-s) ∧ 0 < m * ε ∧
                      ∀ p ∈ Uμ, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                        (∃ v : StrongDual ℝ V, ‖v‖ ≤ M ∧ b ≤ |Q v|) →
                        ∀ t : ℝ, 0 < t → t < m * ε →
                          μ {z ∈ Metric.closedBall z₀ δ | |Q (ν (p,z))| ≤ t} ≤
                            ENNReal.ofReal ((C₀ * m ^ (-s)) * t ^ s)

end CriticalEmbedding.NewBatch01
```

精细DAG（全文10305B Gitb9c65f604dfd36cfef224e1ea910ace103e6544c / SHA2565b8ba1b677bc71b22844a6581dccd83e0e2ec5cdf8409e6faf6ca2e463008557，将先图发布）：C0源论证与复用边界→C1共尾三元组(k+1,1/(k+1),k+1)和失败材料点→C2收敛序列连同p₀的一紧集→C3单个紧集常数同时支配与t<1的rpow反向阶比较→C4成功开窗；G1保留AH17一次调用与原guard，后继Gram只使用新公共引理；N0只调用AH38一次，保留d/U₀/accumulation/dimension及H/Ψ/z₀先于g,x,P和同一U,W,X,ψ,δ,ξ,ν；N1固定μ后对单位Q subtype调用C4得到Uμ⊆U，仍保留原U全部compact分支；N2同CεN/Uμ/K/ν/μ调用AH40；V节点实际严格author/fresh、新公头与保留Gram头完整#print axioms、新匿名可逆同体private审计、显式及默认Lake与双全文publication readback。所有具体命令/输出只在实际运行后计数。

泛型只有PseudoMetricSpace，无局部紧/有限维/完备、f连续/可测或I非空假设。原AH38的CompleteSpace D保留为原生产者输入，不添加到泛型头。匿名头删新增合取与分组括号即逐字还原旧AH38参数/结论3944B/SHA256b0dfa79a5f9a49d881460ed5530c31f8a70d83f24c7b832ca2e233e53db0e2b5。μ先于Uμ/CεN，b/M再后；不重新选宿主、不假定未公开的forward解析芽、不将存在的另一个AH19族冒作已选AH38族。#6实际Hessian/方向，#7实际record入guard，#8/B07物理事件及采样law仍为原owner。

原proof给两头与DAG；原reuse11344B Git70b5e2c200406a82a17f1c50f560ca47a703cd46；原audit5448B Git3868e59f2b03dded69690a5e2b366087811fa133，结论GO_FOR_ADDITIVE_REGISTRATION。根已全文核这些正文。阶段一完整包在main以新expected_sha、force=false发布并根/独审固定commit全文读回之后，才准写实现。无新分支/强推/孙代理/新团队/并行native队列/定时或自动唤醒，不停止原团队。原AH40、AH41、AH41.RC续租。Theorem1及全依赖端到端合龙仍OPEN，继续推进。
