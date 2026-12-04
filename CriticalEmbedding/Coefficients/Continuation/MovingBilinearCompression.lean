module

public import CriticalEmbedding.Coefficients.Continuation.MovingImageCounterexample

/-! The symmetric bilinear restriction of the varying-image example at
manuscript lines 1322–1335, expressed by its ordinary transpose pullback. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation.MovingImage

open Matrix Set

private theorem form_times_image (s : ℝ) : formMatrix s * imageMatrix s = formMatrix s := by
  rw [formMatrix, imageMatrix, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i.val < 18
  · have hi' : i.val < 19 := by omega
    simp [imageWeights, formWeights, hi, hi']
  · by_cases hi' : i.val < 19 <;> simp [imageWeights, formWeights, hi, hi']

/-- In this example the genuine restriction matrix `Aᵀ Q A` agrees with
the ambient symmetric form at every parameter, including rank loss. -/
theorem actualBilinearPullback (s : ℝ) :
    (imageMatrix s).transpose * formMatrix s * imageMatrix s = formMatrix s := by
  have h : (imageMatrix s).transpose * formMatrix s = formMatrix s := by
    simpa only [Matrix.transpose_mul, imageMatrix, formMatrix, Matrix.diagonal_transpose]
      using congrArg Matrix.transpose (form_times_image s)
  rw [h, form_times_image]

/-- The rank of the double-sided restriction is eighteen at zero and
nineteen elsewhere, on images of dimension nineteen and twenty respectively. -/
theorem actualBilinearPullbackRanks (s : ℝ) :
    Module.finrank ℝ (currentImage s) = (if s = 0 then 19 else 20) ∧
      ((imageMatrix s).transpose * formMatrix s * imageMatrix s).rank =
        (if s = 0 then 18 else 19) := by
  refine ⟨(movingImageRanks s).1, ?_⟩
  rw [actualBilinearPullback, Matrix.rank]
  have h := (movingImageRanks s).2
  rwa [currentImage, LinearMap.range_domRestrict, ← LinearMap.range_comp, ← Matrix.mulVecLin_mul,
    form_times_image] at h

/-- The strict ratio holds everywhere on the compact interval. Each proposed
positive floor fails on a strictly positive eigenvalue of the actual pullback. -/
theorem varyingCompressionCounterexample :
    (∀ s ∈ Icc (0 : ℝ) 1, 9 * Module.finrank ℝ (currentImage s) <
      10 * ((imageMatrix s).transpose * formMatrix s * imageMatrix s).rank) ∧
    (∀ κ : ℝ, 0 < κ → ∃ s ∈ Icc (0 : ℝ) 1, 0 < s ∧ s < κ ∧
      ∃ v ∈ currentImage s, ‖v‖ = 1 ∧
        ((imageMatrix s).transpose * formMatrix s * imageMatrix s).mulVecLin v = s • v) := by
  constructor
  · intro s _
    rw [(actualBilinearPullbackRanks s).1, (actualBilinearPullbackRanks s).2]
    by_cases h : s = 0 <;> simp [h]
  · intro κ hκ
    obtain ⟨s, hs, hpos, hsmall, v, hv, hunit, heig, _⟩ := arbitrarilySmallPositiveEigenvalue κ hκ
    exact ⟨s, hs, hpos, hsmall, v, hv, hunit, by simpa only [actualBilinearPullback] using heig⟩

#print axioms actualBilinearPullback
#print axioms actualBilinearPullbackRanks
#print axioms varyingCompressionCounterexample

end CriticalEmbedding.Coefficients.Continuation.MovingImage
