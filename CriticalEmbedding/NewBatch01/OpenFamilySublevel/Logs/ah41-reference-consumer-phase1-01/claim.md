【新增 B01 / AH41.RC 阶段一追加认领｜同一次实际参考族的开材料邻域消费，零新公名】

延续原AH41认领7460368786，明确增加第二个匿名验证入口 CriticalEmbedding/NewBatch01/OpenFamilySublevel/ReferenceConsumer.lean；原Gram/SecondHostConsumer/All/Checks及AH40四源逐字冻结，正在排队的实际gates不增加此入口为前置。公共定理仍恰一个，本次新增公名0、匿名example1。仅本窗既有scope和原三个指定直属，无新团队或孙代理。

root刚独立读取main8af627fbbff082f9bf6f72f49736efc8788897ed、tree661dfbb965eefd003857917ecef3d67be06ce7ea，完整13072项树与741条Issue正文至7462538433。root/control/pins与B01整子树保持，未见适用AGENTS/claims。原登记仅覆盖一个匿名消费者，故在这里补登记；完整当前树目标不存在，全文认领检索无此路径/同一R-Ψ-ψ-K消费。独审另读原claim、当前目录与新74条相关时段评论，未见竞争认领。

实际缺口：AH19已经给同一隐式参考族与角球，但常数在紧材料集T之后选；已有AH41匿名消费从外给σ/K起步。新入口只验证这一次AH19返回的真实ψ、δ、K、V₀可直接交给AH41，并保留所有旧几何/紧T输出。它不重做IFT或一般compact-to-open，不另选第二ψ、角半径或归一化读数。

完整无体文件4994 UTF-8 B（Git7d5be49c9d39933809400f9c24bcc8c5f9823b94、SHA2560a9f0146b445a0ab389bff71da00fb5592f7fc1ba342b89998813972dfe20e11）；单example头4031B（Git2fe815f8f3d5b87d4d71e53d9f0a76b1d0e0c22a、SHAc6643ec4c01ebd636a83f7e3624551452a02ba0b524ae5001aa172390fc75c29）。全文如下，无proof body：
```lean
import CriticalEmbedding.NewBatch01.ReferenceSublevel.Gram
import CriticalEmbedding.NewBatch01.OpenFamilySublevel.Gram
import CriticalEmbedding.NewBatch01.BroadQuadratic.SecondHost

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E F Z V S Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

example
    (R : D × E → F) (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    {O : Set (D × E)} (hO : IsOpen O) (hbase : (p₀, σ₀ z₀) ∈ O)
    (hR : ContDiffOn ℝ ∞ R O)
    (hσ : AnalyticAt ℝ σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (hroot : (fun z => R (p₀, σ₀ z)) =ᶠ[𝓝 z₀] 0)
    (hleft : Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id)
    (honto : Function.Surjective (fderiv ℝ (fun x => R (p₀, x)) (σ₀ z₀)))
    (hdim : finrank ℝ E = finrank ℝ F + finrank ℝ Z)
    {B : Set Z} (hB : IsOpen B) (hzB : z₀ ∈ B)
    (hquad : ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ∀ z ∈ B,
      ¬ (fun y => Q (1, σ₀ y)) =ᶠ[𝓝 z] 0)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V) (G : D → QuadraticForm ℝ (StrongDual ℝ V))
    {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hcoeff : ContDiffOn ℝ ∞ (fun p : D => quadraticCoefficientFunctional
      ((G p).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) P)
    (hG : ∀ p ∈ P, (G p).PosDef) :
    ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen X ∧ σ₀ z₀ ∈ X ∧ U ×ˢ X ⊆ O ∧
      ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
      (∀ p ∈ U, ∀ z ∈ W, ψ (p, z) ∈ X ∧ R (p, ψ (p, z)) = 0 ∧
        Ψ (ψ (p, z)) = z ∧ ∀ x ∈ X, (R (p, x) = 0 ∧ Ψ x = z) ↔ ψ (p, z) = x) ∧
      (∀ z ∈ W, ψ (p₀, z) = σ₀ z) ∧ AnalyticOnNhd ℝ (fun z => ψ (p₀, z)) W ∧
      (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 → ∀ z ∈ W,
        ¬ (fun y => Q (e (1, ψ (p₀, y)))) =ᶠ[𝓝 z] 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
        let K := Metric.closedBall z₀ δ
        IsCompact K ∧ K ⊆ W ∧
        ∃ V₀ : Set D, IsOpen V₀ ∧ p₀ ∈ V₀ ∧ V₀ ⊆ U ∩ P ∧
          let ξ := fun w : D × Z => e (1, ψ w)
          let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
          (∀ p ∈ V₀, ∀ z ∈ W, G p (ν (p, z)) = 1 ∧
            (mixedStressPencil j C (ν (p, z))).ker = (mixedStressPencil j C (ξ (p, z))).ker) ∧
          (∀ T : Set D, IsCompact T → T ⊆ V₀ →
            ∀ μ : Measure Z, IsAddHaarMeasure μ →
              ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
                ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹))) ∧
          ∀ μ : Measure Z, IsAddHaarMeasure μ →
            ∃ (Vμ : Set D) (C₀ ε : ℝ) (N : ℕ),
              IsOpen Vμ ∧ p₀ ∈ Vμ ∧ Vμ ⊆ V₀ ∧ 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
              (∀ p ∈ Vμ, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < ε →
                    μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                      ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))) ∧
              ∀ (b M : ℝ), 0 < b → 0 < M →
                let L := (homogeneousCoordinateEquiv E).toContinuousLinearMap.comp
                  e.symm.toContinuousLinearMap
                let m := b / (((1 + ‖L‖) * M) ^ 2)
                let s := (N : ℝ)⁻¹
                0 < m ∧ 0 < s ∧ 0 < C₀ * m ^ (-s) ∧ 0 < m * ε ∧
                  ∀ p ∈ Vμ, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                    (∃ v : StrongDual ℝ V, ‖v‖ ≤ M ∧ b ≤ |Q v|) →
                      ∀ t : ℝ, 0 < t → t < m * ε →
                        μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                          ENNReal.ofReal ((C₀ * m ^ (-s)) * t ^ s)

end CriticalEmbedding.NewBatch01
```

七步DAG（完整计划5801B，Git3a3ffcfcf610aa804344b295f9ef96dbf048149d，SHAeef4770eb1fbecc64b1f40a7e4cf0f29c6ba34df089a2452be082a605e629066）：
RC0：一次AH19选U/W/X/ψ/δ/K/V₀，保留原R=0、Ψ读回/唯一性、参考ψ=σ₀及解析/非零germ，全部先于μ。
RC1：原Gram-unit/同一mixedStress kernel与全部compact T⊆V₀估计逐字转交。旧T可伸出新Vμ，不能删此分支或把两个指数等同。
RC2：O′=V₀×W开放；V₀⊆U∩P限制hψ，p₀∈V₀及K⊆W给同一guard。
RC3：hcoeff与第一投影复合，hG按V₀⊆P限制；AH19公开han/hphysical按同一K⊆W限制。
RC4：每固定Haar μ一次AH41得到V′和C₀/ε/N，ν仍字面同一个G/e/ψ。
RC5：取Vμ=V′∩V₀，直接保留两边包含、中心与原unit bound，不从乘积包含偷推、不假设材料紧邻域。
RC6：对所有b/M>0一次AH40，传同e/ν/μ/Vμ/K/C₀/ε/N，保留原t/m、mε、C₀m^(-1/N)。

精确直接复用：AH19 Gram6111B/blob38237481664c4bb00410c4d99d8b58e3d2070327；AH41冻结已作者验证Gram5491B/blob720c92dbdd851b87e82133bd60f07c5c4ef7d14b；AH40 SecondHost5185B/blobbfc5534d4b0fb60295db236684e50f5c3b5a168f。后两者canonical发布/独立与Lake门仍按实际进度，不以文本候选冒作已接受库。D的CompleteSpace仅沿用AH19 IFT前提，不向AH41本身追加假设；不要求D有限维/局部紧、Y有限维或新紧材料球。

root、原proof/reuse_bridge/audit均已核完整无体头/七步图/来源与量词。本登记时此新增入口body/native=0。下一步只发布本scope图/精确头/复用审查和先前实际回读票，root与独审全文回读后才写唯一example body。其后单独严格author/independent、实际AH19/AH40/AH41完整type/axioms、显式consumer Lake/default及证据审查；不修改或延后当前八源gates。

真实比较记录进入Vμ、物理Hessian及有界正读数、实际抽样/密度/两标签事件仍原#6/#7/#8/B07负责；不据此构造global F或宣布n₀。当前单线程续跑91843仍是唯一原critical队列；无新分支、强推、定时或自动唤醒，Theorem1仍OPEN，持续推进。
