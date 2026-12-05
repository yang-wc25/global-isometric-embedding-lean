import CriticalEmbedding.NewBatch01.UnitImmersion.MixedStress
import CriticalEmbedding.NewBatch07.Sublevel.CompactImmersedMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Intrinsic measure of a Gram-unit mixed-stress host

The Hausdorff measure on the actual compact image uses the dimension of the
full chart model. Its quadratic sublevel estimate uses the original covectors.
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped ENNReal NNReal

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- On a guarded Gram-unit chart, compare both measures and transfer a bound for
all original normalized quadratic readings with the same exponent and threshold. -/
theorem mixedStress_gram_host_hausdorff_bounds
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z) (μ : Measure Z) [IsAddHaarMeasure μ]
    {K : Set Z} (hK : IsCompact K)
    (hσ : ∀ w ∈ K, AnalyticAt ℝ σ w)
    (hΨ : ∀ w ∈ K, AnalyticAt ℝ Ψ (σ w))
    (hleft : ∀ w ∈ K, Ψ ∘ σ =ᶠ[𝓝 w] id) :
    let ξ := fun w => e (1, σ w)
    let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
    let Pν := (μ.restrict K).map ν
    let M := (Measure.hausdorffMeasure (finrank ℝ Z : ℝ) :
      Measure (StrongDual ℝ V)).restrict (ν '' K)
    ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
      Pν ≤ (a : ℝ≥0∞) • M ∧ M ≤ (b : ℝ≥0∞) • Pν ∧
      ∀ B ε β : ℝ,
        (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
          ∀ t : ℝ, 0 < t → t < ε →
            μ {w ∈ K | |Q (ν w)| ≤ t} ≤ ENNReal.ofReal (B * t ^ β)) →
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
          ∀ t : ℝ, 0 < t → t < ε →
            M {ζ | |Q ζ| ≤ t} ≤ ENNReal.ofReal (((b : ℝ) * B) * t ^ β) := by
  let ξ := fun w => e (1, σ w)
  let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
  let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
  let Ω := Ψ ∘ π
  let M := (Measure.hausdorffMeasure (finrank ℝ Z : ℝ) :
    Measure (StrongDual ℝ V)).restrict (ν '' K)
  have hregular (w) (hw : w ∈ K) :=
    mixedStress_gram_immersion_at j C e G hG σ Ψ w (hσ w hw) (hΨ w hw) (hleft w hw)
  have hf (w) (hw : w ∈ K) : ContDiffAt ℝ 1 ν w := (hregular w hw).2.1.contDiffAt
  have hg (y) (hy : y ∈ ν '' K) : ContDiffAt ℝ 1 Ω y := by
    obtain ⟨w, hw, rfl⟩ := hy
    exact (hregular w hw).2.2.1.contDiffAt
  have hinv : LeftInvOn Ω ν K := fun w hw => (hregular w hw).2.2.2.1.eq_of_nhds
  obtain ⟨a, b, ha, hb, hpush, harea⟩ :=
    NewBatch07.Sublevel.exists_compact_immersed_hausdorff_measure_bounds μ ν Ω hK hf hg hinv
  refine ⟨a, b, ha, hb, hpush, harea, ?_⟩
  intro B ε β hbound Q hQ t ht htε
  let A : Set (StrongDual ℝ V) := {ζ | |Q ζ| ≤ t}
  have hQcon : Continuous (fun ζ => Q ζ) :=
    continuous_iff_continuousAt.mpr fun ζ => (analyticAt_quadratic_of_finiteDimensional Q ζ).continuousAt
  have hA : MeasurableSet A := (isClosed_le hQcon.abs continuous_const).measurableSet
  have hcon : ContinuousOn ν K := fun w hw => (hf w hw).continuousAt.continuousWithinAt
  have hpre : (ν ⁻¹' A) ∩ K = {w ∈ K | |Q (ν w)| ≤ t} :=
    Set.ext fun w => and_comm
  have hmap : (μ.restrict K).map ν A = μ {w ∈ K | |Q (ν w)| ≤ t} := by
    rw [Measure.map_apply_of_aemeasurable (hcon.aemeasurable hK.measurableSet) hA,
      Measure.restrict_apply' hK.measurableSet, hpre]
  calc
    M A ≤ ((b : ℝ≥0∞) • (μ.restrict K).map ν) A := harea A
    _ = (b : ℝ≥0∞) * μ {w ∈ K | |Q (ν w)| ≤ t} := by rw [Measure.smul_apply, smul_eq_mul, hmap]
    _ ≤ (b : ℝ≥0∞) * ENNReal.ofReal (B * t ^ β) :=
      mul_le_mul_of_nonneg_left (hbound Q hQ t ht htε) zero_le
    _ = ENNReal.ofReal (((b : ℝ) * B) * t ^ β) := by
      rw [mul_assoc, ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The actual Gram-unit mixed-stress pencil supplies one immersed host, its
compact guard and the intrinsic quadratic sublevel bound on its image. -/
theorem exists_gram_unit_immersed_mixed_stress_hausdorff_host {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2})
          (Ψ : P → RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          (∀ u ∈ H.source,
            AnalyticAt ℝ (fun w => (H w).val) u ∧ AnalyticAt ℝ Ψ (H u).val ∧
            (Ψ ∘ (fun w => (H w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (H u).val).comp (fderiv ℝ (fun w => (H w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (H w).val) u)) ∧ 0 < c ∧
          (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)|) ∧
          let σ := fun w => (H w).val
          let ξ := fun w => e (1,σ w)
          let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
          let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
          let Ω := Ψ ∘ π
          (∀ w, π (ν w) = σ w) ∧
          (∀ u ∈ H.source,
            AnalyticAt ℝ ν u ∧ AnalyticAt ℝ Ω (ν u) ∧
            (Ω ∘ ν =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ω (ν u)).comp (fderiv ℝ ν u) = ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ ν u) ∧
            0 < G (ξ u) ∧ G (ν u) = 1 ∧
            (mixedStressPencil j C (ν u)).ker = (mixedStressPencil j C (ξ u)).ker ∧
            ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q (ν u) = (G (ξ u))⁻¹ * Q (ξ u)) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
              (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (e (1,(H w).val))| ≤ t} ≤
                    ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹))) ∧
              let β := ((A : ℝ)⁻¹)
              ∃ m : ℝ, 0 < m ∧ (∀ w ∈ Metric.closedBall z δ, m ≤ (G (ξ w))⁻¹) ∧
                0 < C₀ * m ^ (-β) ∧ 0 < m * ε ∧
                (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < m * ε →
                    μ {w ∈ Metric.closedBall z δ | |Q (ν w)| ≤ t} ≤
                      ENNReal.ofReal ((C₀ * m ^ (-β)) * t ^ β)) ∧
                let K := Metric.closedBall z δ
                let Pν := (μ.restrict K).map ν
                let M := (Measure.hausdorffMeasure
                  (finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) : ℝ) :
                  Measure (StrongDual ℝ V)).restrict (ν '' K)
                ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
                  Pν ≤ (a : ℝ≥0∞) • M ∧ M ≤ (b : ℝ≥0∞) • Pν ∧
                  ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < m * ε →
                      M {ζ | |Q ζ| ≤ t} ≤ ENNReal.ofReal (((b : ℝ) * (C₀ * m ^ (-β))) * t ^ β) := by
  obtain ⟨d, U, hU, hU0, hsize, hacc, hosts⟩ :=
    exists_gram_unit_immersed_mixed_stress_host hr j C hC hdim e G hG hrank hn
  refine ⟨d, U, hU, hU0, hsize, hacc, ?_⟩
  intro x hx hxk
  obtain ⟨H, Ψ, z, δ, s, N, c, hδ, hz, hHz, hK, hsub, hguard, hreg, hc, hfloor,
    hπ, hunit, hμ⟩ := hosts x hx hxk
  refine ⟨H, Ψ, z, δ, s, N, c, hδ, hz, hHz, hK, hsub, hguard, hreg, hc, hfloor,
    hπ, hunit, ?_⟩
  intro μ hHaar
  let : IsAddHaarMeasure μ := hHaar
  obtain ⟨C₀, ε, A, hC₀, hε, hA, hraw, m, hm, hmK, hCm, hmε, hgram⟩ := hμ μ hHaar
  refine ⟨C₀, ε, A, hC₀, hε, hA, hraw, m, hm, hmK, hCm, hmε, hgram, ?_⟩
  obtain ⟨a, b, ha, hb, hpush, harea, hQ⟩ :=
    mixedStress_gram_host_hausdorff_bounds j C e G hG (fun w => (H w).val) Ψ μ hK
      (fun w hw => (hreg w (hsub hw)).1)
      (fun w hw => (hreg w (hsub hw)).2.1)
      (fun w hw => (hreg w (hsub hw)).2.2.1)
  exact ⟨a, b, ha, hb, hpush, harea, hQ _ _ _ hgram⟩

end CriticalEmbedding.NewBatch01
