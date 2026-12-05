import CriticalEmbedding.NewBatch01.ActualHosts.MixedStress
import CriticalEmbedding.NewBatch01.ActualHosts.QuadraticSublevel
import CriticalEmbedding.NewBatch01.ActualHosts.UnitJetMenu
import CriticalEmbedding.NewBatch01.HostRefinements.QuadraticNormalization

/-!
# Both estimates on the same original mixed-stress host and guard

At the chosen material mark all angular readings use the original homogeneous
quadratic on the original covectors. The ordinary chart, its closed ball and
the finite directional menu remain fixed when the coordinate Haar measure varies.
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set Filter MeasureTheory Measure
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped Topology

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The original mixed-stress corank-two host supplies both its normalized derivative floor
and its coordinate sublevel bound on the same positive-radius guard. -/
theorem exists_physical_mixed_stress_host_jet_and_sublevel {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun w => (H w).val) H.source ∧ 0 < c ∧
          (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)|) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
              ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < ε →
                    μ {w ∈ Metric.closedBall z δ | |Q (e (1, (H w).val))| ≤ t} ≤
                      ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨d,U,hU,hU0,hdim',hacc,hosts⟩ :=
    exists_physical_mixed_stress_host_jet_floor hr j C hC hdim e hrank hn
  refine ⟨d,U,hU,hU0,hdim',hacc,?_⟩
  intro x hx hxk
  obtain ⟨H,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,han,hpos,hfloor⟩ := hosts x hx hxk
  refine ⟨H,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,han,hpos,hfloor,?_⟩
  intro μ hμ
  let : IsAddHaarMeasure μ := hμ
  let : Nontrivial (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) :=
    ordinary_pivot_model_nontrivial hr
  let σ : (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) → P := fun w => (H w).val
  have hgerm (q : QuadraticForm ℝ (ℝ × P)) (hq : q ≠ 0)
      (w) (hw : w ∈ Metric.closedBall z δ) :
      ¬ (fun y => q (1, σ y)) =ᶠ[𝓝 w] 0 := by
    refine original_quadratic_germ_of_unit_directional_jets σ w ?_ q hq
    intro g hgnorm
    let G : QuadraticForm ℝ (StrongDual ℝ V) := g.comp e.symm.toLinearMap
    have hG (a : ℝ × P) : G (e a) = g a := congrArg g (e.symm_apply_apply a)
    have hpull : G.comp e.toLinearMap = g := by ext a; exact hG a
    have hGnorm : homogeneousCoefficientNorm (G.comp e.toLinearMap) = 1 := by
      rw [hpull]
      exact hgnorm
    obtain ⟨i,_,_,hi⟩ := hfloor G hGnorm w hw
    have hread : (fun v => G (e (1,(H v).val))) = fun v => g (1,σ v) :=
      funext fun v => hG (1,σ v)
    rw [hread] at hi
    exact ⟨i.1,i.2,abs_pos.mp (hpos.trans hi)⟩
  obtain ⟨C₀,ε,A,hC₀,hε,hA,hbound⟩ := all_unit_affine_host_sublevel_bound μ σ hK
    (fun w hw => han w (hsub hw)) hgerm
  refine ⟨C₀,ε,A,hC₀,hε,hA,?_⟩
  intro Q hQ t ht hsmall
  exact hbound (Q.comp e.toLinearMap) hQ t ht hsmall

end CriticalEmbedding.NewBatch01
