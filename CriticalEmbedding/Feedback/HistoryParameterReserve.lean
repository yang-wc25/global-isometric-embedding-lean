import CriticalEmbedding.Convergence.PhysicalPricedGridInputs

/-! # Angular reserve of the installed inventory

The first returned word contributes its full loss to the next ordered
Gram product. Its order already controls both the required angular
separation and the width change of the normal jets. No extra rate or
increase in the depth is needed. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory
  GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

variable (stress : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

private theorem history_folded_loss (N : ℕ) (mask U V W : ForcingSeedRate) :
    V.loss ≤ (foldedPhysicalSeedRate stress N 1 mask U V W 1).loss := by
  let Q := quarticGramSeedRate N U V W 1
  have gram : V.loss ≤ (seedGramRate N U V).loss :=
    le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0)+U.loss from bot_le)
  have paid : V.loss ≤ Q.loss := by
    change V.loss ≤ max (seedGramRate N U V).loss (seedGramRate N V U).loss
    exact gram.trans (le_max_left _ _)
  change V.loss ≤ (0 + mask.loss) + max Q.loss Q.loss
  rw [zero_add,max_self]
  exact paid.trans (le_add_of_nonneg_left bot_le)

/-- The actual order of the first return is accounted for even if the
velocity happens to vanish on an entire sheet. -/
theorem history_return_loss (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (count : ℝ≥0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let fees := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      stress dual basis r m rates costs count
    ((N+2:ℕ):ℝ) ≤ feedbackLossTotal Finset.univ fees := by
  intro N fees
  let d := nativeGridFeedbackDepth n r
  let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    stress dual basis m d rates costs count
  let word := (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    stress dual basis (rates 0) N d (costs.det 0)).2
  let seed := (ForcingSeedRate.fixed (costs.chart 0)).times
    ((book.1 0).positiveRate.times word)
  let mixed := mixedActiveSeedRate 2 costs.primaryCount (ForcingSeedRate.fixed count) seed
  have paid : word.loss ≤ seed.loss := by
    change word.loss ≤ 0 + ((book.1 0).positiveRate.loss + word.loss)
    rw [zero_add]
    exact le_add_of_nonneg_left bot_le
  have placed : seed.loss ≤ mixed.loss :=
    le_add_of_nonneg_left (show 0 ≤ (0:ℝ≥0) + ((2:ℕ):ℝ≥0) * costs.primaryCount.loss from bot_le)
  have velocity : word.loss ≤ (book.2 1).loss := by
    change word.loss ≤ max (costs.mean 0).loss mixed.loss
    exact (paid.trans placed).trans (le_max_right _ _)
  have folded : word.loss ≤ (book.1 1).loss := by
    have stage : book.1 1 = foldedPhysicalSeedRate stress
        (quarticFeedbackSourceOrder m d 1) 1 (costs.mask 1)
        (book.2 0) (book.2 1) (book.2 2) 1 :=
      prepaidGridBook_stage (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        stress dual basis m d rates costs count 1
    rw [stage]
    exact velocity.trans (history_folded_loss stress _ _ _ _ _)
  have price : ((N+2:ℕ):ℝ≥0) ≤ (book.1 1).loss := by
    have eq : word.loss = ((N+2:ℕ):ℝ≥0) :=
      (prepaidGridReturn_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
        stress dual basis (rates 0) N d (costs.det 0)).2
    exact eq.ge.trans folded
  have lift : ((N+2:ℕ):ℝ) ≤ ((book.1 1).loss:ℝ) := by
    simpa only [NNReal.coe_natCast] using NNReal.coe_le_coe.mpr price
  have carry : ((N+2:ℕ):ℝ) ≤ fees 1 := by
    change ((N+2:ℕ):ℝ) ≤ (((1:Fin 3).val+2:ℕ):ℝ)*(costs.primaryCount.loss:ℝ) +
      ((book.1 1).loss:ℝ)
    exact lift.trans (le_add_of_nonneg_left (by positivity))
  exact carry.trans (feedbackLossTotal_term Finset.univ fees (Finset.mem_univ 1))

#print axioms history_return_loss

private theorem history_depth_loss (n r m : ℕ) :
    let d := nativeGridFeedbackDepth n r
    let N := quarticFeedbackBase m d (0 : Fin 2).castSucc
    (1250:ℝ) < ((N+2:ℕ):ℝ) := by
  intro d N
  have margin : physicalFeedbackMargin r ≤ 32/10000 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_le r]
  have depth : 4 < ((d+1:ℕ):ℝ)*physicalFeedbackMargin r :=
    (nativeGridFeedbackDepth_spec n r).1
  have size : (1250:ℝ) < ((d+1:ℕ):ℝ) := by
    linarith only [depth,mul_le_mul_of_nonneg_left margin (show (0:ℝ) ≤ ((d+1:ℕ):ℝ) from Nat.cast_nonneg _)]
  have large : d+1 ≤ N+2 := by
    change d+1 ≤ m+(2-0)*(d+1)+2
    omega
  exact size.trans_le (Nat.cast_le.mpr large)

/-- This uses precisely the three rates, determinant and cut prices
from which the installed physical parameters were selected. -/
theorem history_parameter_reserve (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (costs : NativeGridSeedCosts) (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      stress dual basis r m rates costs count
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    P.η < blockExponent r/400000 ∧ ((N+3:ℕ):ℝ)*P.β ≤ P.η := by
  intro P N
  let fees := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    stress dual basis r m rates costs count
  let lossTotal := feedbackLossTotal Finset.univ fees
  have pos : 0 ≤ lossTotal := feedbackLossTotal_nonneg _ _
  have paid : ((N+2:ℕ):ℝ) ≤ lossTotal :=
    history_return_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) stress dual basis r m rates costs count
  have depth : (1250:ℝ) < lossTotal := (history_depth_loss n r m).trans_le paid
  have angle : P.η ≤ blockExponent r/(320*(1+lossTotal)) := feedbackSamplingEta_block n r lossTotal
  have balance : P.η = feedbackSamplingDenominator n lossTotal * P.β :=
    physicalSamplingParameters_balance n r _ pos
  have rank : ((N+3:ℕ):ℝ) ≤ 1+lossTotal := by
    push_cast at paid ⊢
    linarith only [paid]
  have den : 1+lossTotal ≤ feedbackSamplingDenominator n lossTotal :=
    le_mul_of_one_le_left (by positivity)
      (show (1:ℝ) ≤ 128*(1+(n:ℝ)) by linarith only [show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg _])
  refine ⟨angle.trans_lt ?_,(mul_le_mul_of_nonneg_right (rank.trans den) P.beta_pos.le).trans_eq
    balance.symm⟩
  exact div_lt_div_of_pos_left (blockExponent_pos r) (by norm_num) (by linarith only [depth])

#print axioms history_parameter_reserve

theorem history_priced_reserve (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) :
    let P := pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m rates costs
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    P.η < blockExponent r/400000 ∧ ((N+3:ℕ):ℝ)*P.β ≤ P.η :=
  history_parameter_reserve (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) stress dual basis r m
    (fun i => (rates i).buffered)
    (costs.physicalAtlasPrices A win.window win.closed win.inside r m)
    (nativeGridCountRate «ι» n)

#print axioms history_priced_reserve

end CriticalEmbedding.Convergence
