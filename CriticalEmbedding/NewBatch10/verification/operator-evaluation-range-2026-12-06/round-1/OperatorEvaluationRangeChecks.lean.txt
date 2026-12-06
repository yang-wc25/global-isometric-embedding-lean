import CriticalEmbedding.NewBatch10.OperatorEvaluationRange

/-! # Surjectivity of the full evaluation and the fixed-vector constraint derivatives -/

set_option pp.deepTerms true

open Filter
open scoped Topology

#check @CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap
#print axioms CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap

example {X W V Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X → W →L[ℝ] V) (L : X → V →L[ℝ] Z) (x : X) (w : W)
    (hA : DifferentiableAt ℝ A x) (hL : DifferentiableAt ℝ L x)
    (hann : ∀ᶠ y in 𝓝 x, (L y).comp (A y) = 0)
    (hker : (L x).toLinearMap.ker ≤ (A x).toLinearMap.range)
    (hsurj : Function.Surjective (L x)) :
    Function.Surjective (fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)) ↔
      Function.Surjective (fderiv ℝ (fun y : X ↦ L y (A x w)) x) := by
  let G := fderiv ℝ (fun p : X × W ↦ A p.1 p.2) (x, w)
  let S := fderiv ℝ (fun y : X ↦ L y (A x w)) x
  have hrange : G.toLinearMap.range = S.toLinearMap.range.comap (L x).toLinearMap :=
    CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap A L x w hA hL hann hker
  have htop : (L x).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  change Function.Surjective G.toLinearMap ↔ Function.Surjective S.toLinearMap
  rw [← LinearMap.range_eq_top (f := G.toLinearMap), ← LinearMap.range_eq_top (f := S.toLinearMap),
    hrange, ← LinearMap.range_le_iff_comap, htop, top_le_iff]
