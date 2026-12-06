module

import CriticalEmbedding.NewBatch10.FirstJetParameter

open scoped BigOperators

set_option pp.deepTerms true

example {X F ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (g : ι → X → F) (u₀ : X → F) (x : X)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hu₀ : DifferentiableAt ℝ u₀ x)
    (hspan : Submodule.span ℝ
      (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤)
    (c₀ : ι → ℝ) :
    Function.Surjective
      (fderiv ℝ (fun c : ι → ℝ ↦
        (u₀ x + (∑ i, c i • g i x),
          fderiv ℝ (fun y ↦ u₀ y + ∑ i, c i • g i y) x)) c₀) := by
  classical
  let u (c : ι → ℝ) (y : X) : F := ∑ i, c i • g i y
  let J (c : ι → ℝ) : F × (X →L[ℝ] F) := (u c x, fderiv ℝ (u c) x)
  have hdiff (c : ι → ℝ) : DifferentiableAt ℝ (u c) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun i y ↦ c i • g i y)
      (A' := fun i ↦ c i • fderiv ℝ (g i) x)
      (fun i _ ↦ (hg i).hasFDerivAt.const_smul (c i))).differentiableAt
  have hsplit :
      (fun c : ι → ℝ ↦
        (u₀ x + u c x, fderiv ℝ (fun y ↦ u₀ y + u c y) x)) =
      (fun c ↦ (u₀ x, fderiv ℝ u₀ x) + J c) := by
    funext c
    exact congrArg (fun d : X →L[ℝ] F ↦ (u₀ x + u c x, d))
      (fderiv_fun_add hu₀ (hdiff c))
  have hJ : HasFDerivAt J
      (LinearMap.toContinuousLinearMap
        (Fintype.linearCombination ℝ (fun i ↦ (g i x, fderiv ℝ (g i) x)))) c₀ :=
    CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul g x hg c₀
  change Function.Surjective (fderiv ℝ (fun c : ι → ℝ ↦
    (u₀ x + u c x, fderiv ℝ (fun y ↦ u₀ y + u c y) x)) c₀)
  rw [hsplit, fderiv_const_add, hJ.fderiv]
  exact (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ
    (fun i ↦ (g i x, fderiv ℝ (g i) x))).mp hspan

#check @CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul
#print axioms CriticalEmbedding.NewBatch10.hasFDerivAt_firstJet_sum_smul
