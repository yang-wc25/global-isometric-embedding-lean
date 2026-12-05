import CriticalEmbedding.NewBatch01.HostRefinements.ImmersedOrdinaryHosts
import CriticalEmbedding.NewBatch01.Continuation.PencilHostProduction

/-!
# Immersed charts of the same original square-pencil locus

The actual Schur chart and its ambient left inverse pass through the local
rank/corank predicate identification together. All estimates use this chart.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The true corank-two pencil host has an analytic ambient left inverse on
the same chart that detects the original quadratic germs. -/
theorem exists_immersed_square_pencil_hosts {r : ℕ} (hr : 4 ≤ r)
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ B.ker = r)
    (D : X →L[ℝ] (V →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 4 = finrank ℝ X ∧
      (0 : X) ∈ closure {y : X | finrank ℝ (B + D y).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (B + D x).ker = 2 →
        ∃ (e : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
            {y : X // finrank ℝ (B + D y).ker = 2})
          (Ψ : X → RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ)),
          z ∈ e.source ∧ (e z).val = x ∧
          (∀ u ∈ e.source,
            AnalyticAt ℝ (fun w => (e w).val) u ∧ AnalyticAt ℝ Ψ (e u).val ∧
            (Ψ ∘ (fun w => (e w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (e u).val).comp (fderiv ℝ (fun w => (e w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (e w).val) u)) ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × X)), Q ≠ 0 →
            ∀ u ∈ e.source, (e u).val ∈ U →
              ¬ (fun w => Q (1, (e w).val)) =ᶠ[𝓝 u] 0 := by
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hc : finrank ℝ B.rangeᗮ = r := by omega
  let b := finBasisOfFinrankEq ℝ B.ker hcorank
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ hc
  let A := schurOperatorCoordinates B b c
  let K := fun x : X => A (rankQSchur B (B + D x))
  let T := A.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  obtain ⟨h0, ha, hd⟩ := actual_pencil_schur_data B b c D
  have ht : Function.Surjective T := A.surjective.comp hD
  obtain ⟨U₀, hU₀, hU₀0, hdim, hKacc, hhosts⟩ :=
    exists_immersed_ordinary_hosts hr K T h0 ha hd ht
  let O := {x : X | (rankQBlockA B (B + D x)).IsInvertible}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff B).continuous.comp (continuous_const.add D.continuous))
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hO0 : (0 : X) ∈ O := by simpa [O] using hi
  let p : X → Prop := fun x => (K x).rank = r - 2
  let q : X → Prop := fun x => finrank ℝ (B + D x).ker = 2
  have hiff (x : X) (hx : x ∈ O) : p x ↔ q x :=
    (original_corank_two_iff_schur_rank (by omega) B (B + D x) b c hx).symm
  have hacc : (0 : X) ∈ closure {x : X | q x} := by
    apply mem_closure_iff.mpr
    intro U hU hU0
    obtain ⟨x, hx, hkx⟩ := mem_closure_iff.mp hKacc (U ∩ O) (hU.inter hO) ⟨hU0, hO0⟩
    exact ⟨x, hx.1, (hiff x hx.2).mp hkx⟩
  refine ⟨finrank ℝ T.ker, U₀ ∩ O, hU₀.inter hO, ⟨hU₀0, hO0⟩, hdim, hacc, ?_⟩
  intro x hx hxq
  have hxp : p x := (hiff x hx.2).mpr hxq
  obtain ⟨G, Ψ, z, hzG, hGz, hGreg, hGgerm⟩ := hhosts x hx.1 hxp
  let R := localPredicateChart p q O hO hiff x hx.2 hxp
  let e := G.trans R
  have hz : z ∈ e.source := by
    refine ⟨hzG, ?_⟩
    change (G z).val ∈ O
    rw [hGz]
    exact hx.2
  have hval (w) (hw : w ∈ e.source) : (e w).val = (G w).val :=
    localPredicateChart_apply_val p q O hO hiff x hx.2 hxp (G w) hw.2
  have heq (w) (hw : w ∈ e.source) :
      (fun t => (e t).val) =ᶠ[𝓝 w] fun t => (G t).val :=
    localPredicateChart_comp_val_eventuallyEq p q O hO hiff x hx.2 hxp G
      (G.continuousAt hw.1) hw.2
  refine ⟨e, Ψ, z, hz, (hval z hz).trans hGz, ?_, ?_⟩
  · intro w hw
    obtain ⟨haG, haΨ, hnear, hsplit, hinj⟩ := hGreg w hw.1
    have hdread := (heq w hw).fderiv_eq (𝕜 := ℝ)
    refine ⟨haG.congr (heq w hw).symm, ?_, ?_, ?_, ?_⟩
    · rw [hval w hw]
      exact haΨ
    · have hread : (Ψ ∘ (fun t => (e t).val)) =ᶠ[𝓝 w]
          Ψ ∘ (fun t => (G t).val) :=
        (heq w hw).mono fun t ht' => congrArg Ψ ht'
      exact hread.trans hnear
    · rw [hval w hw, hdread]
      exact hsplit
    · rw [hdread]
      exact hinj
  · intro Q hQ w hw hwu hzero
    have hGU : (G w).val ∈ U₀ := by
      rw [← hval w hw]
      exact hwu.1
    apply hGgerm Q hQ w hw.1 hGU
    have hQeq : (fun t => Q (1, (G t).val)) =ᶠ[𝓝 w] fun t => Q (1, (e t).val) :=
      (heq w hw).mono fun t ht' => congrArg (fun v => Q (1, v)) ht'.symm
    exact hQeq.trans hzero

/-- Keep the original-pencil chart and its ambient left inverse while selecting
one compact coordinate guard for both original-quadratic estimates. -/
theorem exists_immersed_square_pencil_host_estimates {r : ℕ} (hr : 4 ≤ r)
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ B.ker = r)
    (D : X →L[ℝ] (V →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 4 = finrank ℝ X ∧
      (0 : X) ∈ closure {y : X | finrank ℝ (B + D y).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (B + D x).ker = 2 →
        ∃ (e : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
            {y : X // finrank ℝ (B + D y).ker = 2})
          (Ψ : X → RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ e.source ∧ (e z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ e.source ∧
          (∀ w ∈ Metric.closedBall z δ, (e w).val ∈ U) ∧
          (∀ u ∈ e.source,
            AnalyticAt ℝ (fun w => (e w).val) u ∧ AnalyticAt ℝ Ψ (e u).val ∧
            (Ψ ∘ (fun w => (e w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (e u).val).comp (fderiv ℝ (fun w => (e w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (e w).val) u)) ∧ 0 < c ∧
          (∀ (Q : QuadraticForm ℝ (ℝ × X)), homogeneousCoefficientNorm Q = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun u => Q (1, (e u).val)) w (fun _ => j.2)|) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C ε : ℝ) (A : ℕ), 0 < C ∧ 0 < ε ∧ 0 < A ∧
              ∀ (Q : QuadraticForm ℝ (ℝ × X)), homogeneousCoefficientNorm Q = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (1, (e w).val)| ≤ t} ≤
                    ENNReal.ofReal (C * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨d, U, hU, hU0, hdim, hacc, hosts⟩ :=
    exists_immersed_square_pencil_hosts hr B hsquare hcorank D hD
  refine ⟨d, U, hU, hU0, hdim, hacc, ?_⟩
  intro x hx hxrank
  obtain ⟨e, Ψ, z, hz, hez, hregular, hgerm⟩ := hosts x hx hxrank
  have han : AnalyticOnNhd ℝ (fun w => (e w).val) e.source := fun u hu => (hregular u hu).1
  have hzu : (e z).val ∈ U := by rw [hez]; exact hx
  obtain ⟨δ, s, N, c, hδ, hK, hsub, hguard, hc, hfloor⟩ :=
    exists_compact_affine_host_jet_guard e U hU z hz hzu han hgerm
  refine ⟨e, Ψ, z, δ, s, N, c, hδ, hz, hez, hK, hsub, hguard, hregular, hc, hfloor, ?_⟩
  intro μ hμ
  let : IsAddHaarMeasure μ := hμ
  let : Nontrivial (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) := ordinary_pivot_model_nontrivial hr
  exact all_unit_affine_host_sublevel_bound μ (fun w => (e w).val) hK
    (fun w hw => han w (hsub hw))
    (fun Q hQ w hw => hgerm Q hQ w (hsub hw) (hguard w hw))

end CriticalEmbedding.NewBatch01
