import CriticalEmbedding.NewBatch01.UnitImmersion.Gram
import CriticalEmbedding.NewBatch01.ImmersedPencils.MixedStress

/-!
# Gram-unit immersed parametrizations for the original mixed-stress host
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- One chart carries the raw finite derivatives, the Gram-unit split immersion of its
angular covectors, and both measure estimates with the same guard and power. -/
theorem exists_gram_unit_immersed_mixed_stress_host {r : ℕ} (hr : 4 ≤ r)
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
                ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < m * ε →
                    μ {w ∈ Metric.closedBall z δ | |Q (ν w)| ≤ t} ≤
                      ENNReal.ofReal ((C₀ * m ^ (-β)) * t ^ β) := by
  obtain ⟨d,U,hU,hU0,hdim',hacc,hosts⟩ :=
    exists_immersed_physical_mixed_stress_host_estimates hr j C hC hdim e hrank hn
  refine ⟨d,U,hU,hU0,hdim',hacc,?_⟩
  intro x hx hxk
  obtain ⟨H,Ψ,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,hreg,hpos,hfloor,hμ⟩ :=
    hosts x hx hxk
  have hunit (u) (hu : u ∈ H.source) :=
    mixedStress_gram_immersion_at j C e G hG (fun w => (H w).val) Ψ u
      (hreg u hu).1 (hreg u hu).2.1 (hreg u hu).2.2.1
  refine ⟨H,Ψ,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,hreg,hpos,hfloor,(hunit z hz).1,?_,?_⟩
  · intro u hu
    obtain ⟨_,hν,hΩ,hnear,hsplit,hinj,hGunit,hker,hread⟩ := hunit u hu
    exact ⟨hν,hΩ,hnear,hsplit,hinj,(mixedStress_gram_unit_readings j C e G hG (H u).val).1,
      hGunit,hker,hread⟩
  · intro μ hHaar
    obtain ⟨C₀,ε,A,hC₀,hε,hA,hbound⟩ := hμ μ hHaar
    refine ⟨C₀,ε,A,hC₀,hε,hA,hbound,?_⟩
    have hcon : ContinuousOn (fun w => (H w).val) (Metric.closedBall z δ) :=
      fun w hw => (hreg w (hsub hw)).1.continuousAt.continuousWithinAt
    exact mixedStress_gram_sublevel_on_guard μ hK (fun w => (H w).val) hcon e G hG hC₀ hε hbound

end CriticalEmbedding.NewBatch01
