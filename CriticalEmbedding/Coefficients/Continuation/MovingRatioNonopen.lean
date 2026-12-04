module

public import CriticalEmbedding.Coefficients.Continuation.MovingBilinearCompression

/-! Manuscript lines 1322–1335 give a restriction rank test relative to the
current image on each rank chart. Lines 1465–1471 concern persistence under
the actual chosen coupling. This example tests the general inference from
the chartwise ratio to one neighborhood over all compact marks. Its specific
perturbation is a translated diagonal form. Identifying the behavior of the
manuscript's particular coupling requires its own geometric hypotheses.
At dimension twenty the baseline ambient form has rank eighteen at the
origin, below the ambient bound in line 1321. The example tests the
chartwise restriction hypothesis in isolation, without constructing the
manuscript's stress bundle or its prescribed measurements. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation.MovingImage

open Set Matrix Topology

/-- The first nineteen slots of the image map are the identity for every
mark. All nonzero entries of the other form are supported in these slots. -/
theorem mixedBilinearPullback (s u : ℝ) :
    (imageMatrix s).transpose * formMatrix u * imageMatrix s = formMatrix u := by
  simp only [imageMatrix, formMatrix, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i.val < 18
  · have hi' : i.val < 19 := by omega
    simp [imageWeights, formWeights, hi, hi']
  · by_cases hi' : i.val < 19 <;> simp [imageWeights, formWeights, hi, hi']

/-- Both the image parametrization and the translated form are continuous
jointly in the perturbation parameter and material mark. -/
theorem shiftedFormFamilyContinuous :
    Continuous (fun z : ℝ × ℝ => (imageMatrix z.2, formMatrix (z.2 - z.1))) := by
  exact (matrixFamilyContinuous.1.comp continuous_snd).prodMk
    (matrixFamilyContinuous.2.comp (continuous_snd.sub continuous_fst))

/-- The baseline ratio test imposed simultaneously on the compact interval. -/
def preservesMovingRatio (t : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, 9 * Module.finrank ℝ (currentImage s) <
    10 * ((imageMatrix s).transpose * formMatrix (s - t) * imageMatrix s).rank

theorem baselinePreservesMovingRatio : preservesMovingRatio 0 := by
  intro s hs
  simpa only [sub_zero] using varyingCompressionCounterexample.1 s hs

/-- Every neighborhood contains a positive perturbation and a mark in the
same compact interval where the strict ninety-percent ratio fails. -/
theorem ratioFailureInEveryNeighborhood (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∃ t ∈ U, 0 < t ∧ ∃ s ∈ Icc (0 : ℝ) 1, ¬ 9 * Module.finrank ℝ (currentImage s) <
      10 * ((imageMatrix s).transpose * formMatrix (s - t) * imageMatrix s).rank := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let t := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have htU : t ∈ U := by
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htδ
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hzero : (formMatrix 0).rank = 18 := by
    simpa [actualBilinearPullback] using (actualBilinearPullbackRanks 0).2
  refine ⟨t, htU, ht, t, ⟨ht.le, ht₁⟩, ?_⟩
  rw [sub_self, mixedBilinearPullback, hzero, (movingImageRanks t).1, if_neg ht.ne']
  decide

/-- The set of perturbations satisfying the strict moving-image rank ratio
at all marks contains zero but is not a neighborhood of zero. -/
theorem movingRatioNotNeighborhood :
    preservesMovingRatio 0 ∧ {t : ℝ | preservesMovingRatio t} ∉ 𝓝 (0 : ℝ) := by
  refine ⟨baselinePreservesMovingRatio, ?_⟩
  intro h
  obtain ⟨t, hgood, _, s, hs, hbad⟩ := ratioFailureInEveryNeighborhood _ h
  exact hbad (hgood s hs)

#print axioms mixedBilinearPullback
#print axioms shiftedFormFamilyContinuous
#print axioms baselinePreservesMovingRatio
#print axioms ratioFailureInEveryNeighborhood
#print axioms movingRatioNotNeighborhood

end CriticalEmbedding.Coefficients.Continuation.MovingImage
