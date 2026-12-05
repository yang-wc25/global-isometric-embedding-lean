import CriticalEmbedding.NewBatch09.GramOperators
import CriticalEmbedding.NewBatch09.PhysicalGramSeries
import CriticalEmbedding.NewBatch09.TensorGramSeries
import CriticalEmbedding.NewBatch09.RectangularLimits
import CriticalEmbedding.NewBatch09.FullPhysicalGramSeries
import CriticalEmbedding.NewBatch09.SymmetricGramSeries
import CriticalEmbedding.NewBatch09.NativePhysicalGramSeries

/-!
# Checks on the ordered Gram expansion

Two scalar coordinate functions on the plane have different cross terms
on the same ordered pair of tangent vectors. The derivative of their sum
is the sum of the coordinate projections.
-/

noncomputable section

open scoped BigOperators

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

private abbrev firstCoord := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev secondCoord := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- On these two tangent vectors only the first ordering contributes. -/
theorem orderedGram_coordinate_cross_terms :
    orderedGram firstCoord secondCoord (1, 0) (0, 1) = 1 ∧
    orderedGram secondCoord firstCoord (1, 0) (0, 1) = 0 := by
  simp [orderedGram_apply, firstCoord, secondCoord]

/-- Keeping only the two individual squared derivatives changes the tensor
of the physical sum, even for linear coordinate functions. -/
theorem orderedGram_coordinate_diagonal_insufficient :
    orderedGram (firstCoord + secondCoord) (firstCoord + secondCoord) (1, 0) (0, 1) ≠
    orderedGram firstCoord firstCoord (1, 0) (0, 1) +
      orderedGram secondCoord secondCoord (1, 0) (0, 1) := by
  simp [orderedGram_apply, firstCoord, secondCoord]

/-- The manuscript averages those two distinct readings at the same vectors. -/
theorem symmetricGram_coordinate_half :
    symmetricGram firstCoord secondCoord (1, 0) (0, 1) = (1 / 2 : ℝ) := by
  simp [symmetricGram_apply, firstCoord, secondCoord]

/-- A zero displacement tail is compatible with a nonzero residual
against a different prescribed metric at the same tangent vector. -/
theorem zero_increment_residual_example :
    let D := ContinuousLinearMap.id ℝ ℝ + ∑' _j : ℕ, (0 : ℝ →L[ℝ] ℝ)
    (4 : ℝ) - orderedGram D D 1 1 = 3 := by
  dsimp only
  norm_num [orderedGram_apply]

/-- The reference is index zero for both orderings of the mixed series.
The increment at index zero of the original history is retained at index one. -/
theorem mixed_rows_withReference {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : X → H) (u : ℕ → X → H) (v w y : X) (j : ℕ) :
    chartGramPair (withReference F u) v w (0, j+1) y =
      inner ℝ (fderiv ℝ F y v) (fderiv ℝ (u j) y w) ∧
    chartGramPair (withReference F u) v w (j+1, 0) y =
      inner ℝ (fderiv ℝ (u j) y v) (fderiv ℝ F y w) := ⟨rfl, rfl⟩

/-- At physical stage `k`, the augmented prefix has length `k+1`. In
particular, stage zero retains exactly the initial derivative. -/
theorem augmented_prefix_eq {Y : Type*} [AddCommMonoid Y]
    (initial : Y) (increments : ℕ → Y) (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), withReference initial increments j) =
      initial + ∑ j ∈ Finset.range k, increments j := by
  rw [Finset.sum_range_succ']
  exact add_comm _ _

/-- A direct consumer fixes the scope of both summands of the mixed series. -/
example (A : ℝ →L[ℝ] ℝ) (D : ℕ → ℝ →L[ℝ] ℝ)
    (hD : Summable fun j => ‖D j‖) :
    orderedGram (A + ∑' j, D j) (A + ∑' j, D j) =
      orderedGram A A +
        (∑' j : ℕ, (orderedGram A (D j) + orderedGram (D j) A)) +
        (∑' p : ℕ × ℕ, orderedGram (D p.1) (D p.2)) :=
  gram_series_expansion A D hD

#check @bilinear_norm_summable
#check @bilinear_tsum
#check @bilinear_rectangle
#check @bilinear_rectangle_tail
#check @bilinear_omitted_norms
#check @gram_prefix_expansion
#check @gram_mixed_norm_summable
#check @gram_series_expansion
#check @compactJetMajorant
#check @orderedGramJetMajorant
#check @chartDerivativeSeries
#check @chartGramSeries_eq
#check @chartGramTensor_jet_le
#check @tensorGramJetMajorant
#check @smooth_gramSubseries
#check @smooth_orderedGramSeries
#check @finiteBlocks_chartGramSeries
#check @physicalDerivativeSeries
#check @actualSeries_inducedMetric_expansion
#check @finiteBlocks_tensorGramSeries
#check @nativeFiniteBlocks_tensorGramSeries

#print axioms bilinear_norm_summable
#print axioms bilinear_tsum
#print axioms bilinear_rectangle
#print axioms bilinear_rectangle_tail
#print axioms bilinear_omitted_norms
#print axioms orderedGram
#print axioms orderedGram_apply
#print axioms norm_orderedGram_le_one
#print axioms gram_mixed_norm_summable
#print axioms gram_prefix_expansion
#print axioms gram_series_expansion
#print axioms chartGramPair
#print axioms withReference
#print axioms squarePrefixes_tendsto
#print axioms hasSum_squarePrefixes
#print axioms uniform_squarePrefixes
#print axioms compactJetMajorant
#print axioms orderedGramJetMajorant
#print axioms chartDerivativeSeries
#print axioms chartGramSeries_eq
#print axioms chartGramTensor
#print axioms chartGramTensor_apply
#print axioms chartGramTensor_contDiffOn
#print axioms chartGramTensor_jet_le
#print axioms tensorGramJetMajorant
#print axioms smooth_tensorGramSeries
#print axioms smooth_tensorGramSubseries
#print axioms tensorGram_squarePrefix_convergence
#print axioms tensorGramSeries_eq
#print axioms smooth_gramSubseries
#print axioms smooth_productSubseries
#print axioms smooth_productSeries
#print axioms smooth_orderedGramSeries
#print axioms finiteBlocks_chartGramSeries
#print axioms PricedChartJets
#print axioms physicalChartPrices
#print axioms physicalDerivativeSeries
#print axioms actualSeries_inducedMetric_expansion
#print axioms finiteBlocks_tensorGramSeries
#print axioms physicalPrefix_tensor_eq
#print axioms PhysicalGramBuffer
#print axioms nativeFiniteBlocks_tensorGramSeries
#print axioms orderedGram_coordinate_cross_terms
#print axioms orderedGram_coordinate_diagonal_insufficient
#print axioms mixed_rows_withReference
#print axioms augmented_prefix_eq
#print axioms symmetricGram
#print axioms symmetricGram_apply
#print axioms symmetricGram_swap_slots
#print axioms symmetricGram_self
#print axioms symmetricGram_square
#print axioms symmetricGram_prefix_expansion
#print axioms symmetricGram_tsum
#print axioms symmetricGram_series_expansion
#print axioms prescribedGram_residual_tail
#print axioms chart_prescribedGram_residual_tail
#print axioms symmetricGram_coordinate_half
#print axioms zero_increment_residual_example

end CriticalEmbedding.NewBatch09
