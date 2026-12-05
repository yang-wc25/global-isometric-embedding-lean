import CriticalEmbedding.NewBatch01.ActualHosts.QuadraticSublevel
import CriticalEmbedding.NewBatch01.ActualHosts.UnitJetMenu
import CriticalEmbedding.NewBatch01.Continuation.PencilHostProduction

/-!
# A coordinate sublevel estimate on each ordinary host of the original pencil

For one fixed material mark the chart and its positive closed-ball guard
are chosen before the additive Haar measure and before the quadratic form.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set MeasureTheory Measure
open CriticalEmbedding.Coefficients.Continuation

namespace CriticalEmbedding.NewBatch01

variable {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Through each nearby ordinary point of the actual operator pencil, a single chart
carries a compact coordinate ball on which all normalized original quadratics satisfy
one power sublevel bound for each additive Haar measure of that coordinate space. -/
theorem exists_square_pencil_host_sublevel_bound {r : ℕ} (hr : 4 ≤ r)
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ B.ker = r)
    (D : X →L[ℝ] (V →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 4 = finrank ℝ X ∧
      (0 : X) ∈ closure {p : X | finrank ℝ (B + D p).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (B + D x).ker = 2 →
        ∃ (e : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : X // finrank ℝ (B + D p).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) (δ : ℝ),
          0 < δ ∧ z ∈ e.source ∧ (e z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ e.source ∧
          (∀ w ∈ Metric.closedBall z δ, (e w).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun w => (e w).val) e.source ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
              ∀ Q : QuadraticForm ℝ (ℝ × X), homogeneousCoefficientNorm Q = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (1, (e w).val)| ≤ t} ≤
                    ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨d,U,hU,hU0,hdim,hacc,hosts⟩ :=
    exists_square_pencil_ordinary_hosts hr B hsquare hcorank D hD
  refine ⟨d,U,hU,hU0,hdim,hacc,?_⟩
  intro x hx hxk
  obtain ⟨e,z,hz,hez,han,hgerm⟩ := hosts x hx hxk
  have hzu : (e z).val ∈ U := hez.symm ▸ hx
  obtain ⟨δ,_,_,_,hδ,hK,hsub,hguard,_,_⟩ :=
    exists_compact_affine_host_jet_guard e U hU z hz hzu han hgerm
  refine ⟨e,z,δ,hδ,hz,hez,hK,hsub,hguard,han,?_⟩
  intro μ hμ
  let : IsAddHaarMeasure μ := hμ
  let : Nontrivial (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) :=
    ordinary_pivot_model_nontrivial hr
  exact all_unit_affine_host_sublevel_bound μ (fun w => (e w).val) hK
    (fun w hw => han w (hsub hw))
    (fun Q hQ w hw => hgerm Q hQ w (hsub hw) (hguard w hw))

end CriticalEmbedding.NewBatch01
