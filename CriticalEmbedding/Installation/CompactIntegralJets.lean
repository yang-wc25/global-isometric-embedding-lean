import CriticalEmbedding.Installation.PulsePrimitive
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Derivatives of the literal compact parameter integral

The derivative is the integral of the actual material derivative of the
same integrand. Local domination is obtained from a compact physical ball
and the compact interval, not postulated as a new analytic assumption.
-/

set_option autoImplicit false
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.CompactIntegralJets

universe u

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def materialDerivative (F : X × ℝ → W) (z : X × ℝ) : X →L[ℝ] W :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)

omit [FiniteDimensional ℝ X] [CompleteSpace W] in
private theorem slice_fderiv (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) (x : X) (hx : x ∈ O) (t : ℝ) :
    materialDerivative F (x,t) = fderiv ℝ (fun y => F (y,t)) x := by
  have h := ((hF.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hx,mem_univ t⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  exact h.fderiv.symm

omit [CompleteSpace W] in
/-- The complete material differential of the real integral on [0,1]. -/
theorem integral_hasFDerivAt (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) (x : X) (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (y,t))
      (∫ t in (0:ℝ)..1, materialDerivative F (x,t)) x := by
  have hopen : IsOpen (O ×ˢ (univ : Set ℝ)) := hO.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ (materialDerivative F) (O ×ˢ univ) :=
    (hF.fderiv_of_isOpen hopen (by simp)).clm_comp contDiffOn_const
  have hslice (y : X) (hy : y ∈ O) : Continuous (fun t : ℝ => F (y,t)) := by
    apply continuousOn_univ.mp
    exact hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t _ => ⟨hy,mem_univ t⟩)
  have hDslice : Continuous (fun t : ℝ => materialDerivative F (x,t)) := by
    apply continuousOn_univ.mp
    exact hD.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t _ => ⟨hx,mem_univ t⟩)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  have hclosed : closedBall x (δ/2) ⊆ O := by
    intro y hy
    apply hball
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (by linarith)
  have hprod : closedBall x (δ/2) ×ˢ Icc (0:ℝ) 1 ⊆ O ×ˢ univ :=
    Set.prod_mono hclosed (subset_univ _)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x (δ/2)).prod isCompact_Icc)
    |>.exists_bound_of_continuousOn (hD.continuousOn.mono hprod)
  have hder (y : X) (hy : y ∈ O) (t : ℝ) :
      HasFDerivAt (fun z => F (z,t)) (materialDerivative F (y,t)) y :=
    ((hF.contDiffAt (hopen.mem_nhds ⟨hy,mem_univ t⟩)).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => materialDerivative F (y,t))
    (bound := fun _ => C) (s := ball x (δ/2))
    (ball_mem_nhds x (show 0 < δ/2 by linarith)) ?_
    ((hslice x hx).intervalIntegrable _ _) hDslice.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_
  · filter_upwards [ball_mem_nhds x (show 0 < δ/2 by linarith)] with y hy
    exact (hslice y (hclosed (ball_subset_closedBall hy))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t ht y hy
    have ht' : t ∈ Icc (0:ℝ) 1 := by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
      exact ⟨ht.1.le,ht.2⟩
    exact hC (y,t) ⟨ball_subset_closedBall hy,ht'⟩
  · exact Filter.Eventually.of_forall (fun t _ y hy => hder y (hclosed (ball_subset_closedBall hy)) t)

/-- The norm of every genuine material tensor passes through the compact
average with coefficient one. The input bounds the original slice jets. -/
theorem integral_material_jet_bound (j : ℕ) (F : X × ℝ → W) (O : Set X) (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (O ×ˢ univ)) (C : ℝ)
    (hbound : ∀ x ∈ O, ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun y => F (y,t)) x‖ ≤ C) :
    ∀ x ∈ O, ‖iteratedFDeriv ℝ j (fun y => ∫ t in (0:ℝ)..1, F (y,t)) x‖ ≤ C := by
  induction j generalizing W with
  | zero =>
    intro x hx
    rw [norm_iteratedFDeriv_zero]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := fun t => F (x,t)) (C := C) (by
        intro t ht
        rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
        simpa only [norm_iteratedFDeriv_zero] using hbound x hx t ⟨ht.1.le,ht.2⟩)
    simpa only [sub_zero,abs_one,mul_one] using h
  | succ j ih =>
    have hD : ContDiffOn ℝ ∞ (materialDerivative F) (O ×ˢ univ) :=
      (hF.fderiv_of_isOpen (hO.prod isOpen_univ) (by simp)).clm_comp contDiffOn_const
    have hjet : ∀ x ∈ O, ∀ t ∈ Icc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ j (fun y => materialDerivative F (y,t)) x‖ ≤ C := by
      intro x hx t ht
      have he : (fun y => materialDerivative F (y,t)) =ᶠ[𝓝 x]
          fderiv ℝ (fun y => F (y,t)) :=
        Filter.eventually_of_mem (hO.mem_nhds hx) (fun y hy => slice_fderiv F O hO hF y hy t)
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,norm_iteratedFDeriv_fderiv]
      exact hbound x hx t ht
    have h := ih (materialDerivative F) hD hjet
    intro x hx
    have he : fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, F (y,t)) =ᶠ[𝓝 x]
        (fun y => ∫ t in (0:ℝ)..1, materialDerivative F (y,t)) :=
      Filter.eventually_of_mem (hO.mem_nhds hx)
        (fun y hy => (integral_hasFDerivAt F O hO hF y hy).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact h x hx

#print axioms integral_hasFDerivAt
#print axioms integral_material_jet_bound

end CriticalEmbedding.Installation.CompactIntegralJets
