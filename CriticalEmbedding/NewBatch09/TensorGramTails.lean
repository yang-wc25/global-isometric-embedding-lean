import CriticalEmbedding.NewBatch09.TensorGramSeries
import Mathlib.Analysis.Normed.Operator.Mul

/-! Quantitative tails of every full Gram-tensor jet.

The price sequence must include the physical reference when it is applied to
the Gram of a reference plus increments. For that augmented sequence, a stage
with `l` installed increments is the square of side `l+1`.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

/-- The explicit binomial price retains both ordered slots at every order. -/
def tensorGramJetPrice (a : ℕ → ℕ → ℝ) (k : ℕ) (p : ℕ × ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
    (a (d+1) p.1 * a (k-d+1) p.2)

/-- Two strips cover the complement of a rectangular truncation. The first
slot's tail is paired with the entire second slot, not only its tail. -/
def tensorGramTailPrice (a : ℕ → ℕ → ℝ) (k : ℕ) (s t : Finset ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
    ((∑' i : {i // i ∉ s}, a (d+1) i) * (∑' j, a (k-d+1) j) +
      (∑ i ∈ s, a (d+1) i) * (∑' j : {j // j ∉ t}, a (k-d+1) j))

/-- For the very same all-order price family, each square remainder price
tends to zero over finite subsets. No new rate or orthogonality is assumed. -/
theorem tensorGramTailPrice_tendsto (a : ℕ → ℕ → ℝ)
    (ha : ∀ k, Summable (a k)) (k : ℕ) :
    Tendsto (fun s : Finset ℕ => tensorGramTailPrice a k s s) atTop (𝓝 0) := by
  have hterm (d : ℕ) : Tendsto (fun s : Finset ℕ => (k.choose d : ℝ) *
      ((∑' i : {i // i ∉ s}, a (d+1) i) * (∑' j, a (k-d+1) j) +
        (∑ i ∈ s, a (d+1) i) * (∑' j : {j // j ∉ s}, a (k-d+1) j)))
      atTop (𝓝 0) := by
    have hleft := (tendsto_tsum_compl_atTop_zero (a (d+1))).mul_const
      (∑' j, a (k-d+1) j)
    have hprefix : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, a (d+1) i)
        atTop (𝓝 (∑' i, a (d+1) i)) := (ha (d+1)).hasSum
    have hright := hprefix.mul (tendsto_tsum_compl_atTop_zero (a (k-d+1)))
    simpa only [zero_mul, mul_zero, zero_add] using
      (hleft.add hright).const_mul (k.choose d : ℝ)
  simpa only [tensorGramTailPrice, Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.range (k+1)) (fun d _ => hterm d)

/-- The true physical prefix contains its reference at index zero, so its
square side is `l+1`. This exact scalar bound still tends to zero. -/
theorem tensorGramTailPrice_range_tendsto (a : ℕ → ℕ → ℝ)
    (ha : ∀ k, Summable (a k)) (k : ℕ) :
    Tendsto (fun l : ℕ => tensorGramTailPrice a k
      (Finset.range (l+1)) (Finset.range (l+1))) atTop (𝓝 0) :=
  (tensorGramTailPrice_tendsto a ha k).comp
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))

theorem tensorGramJetPrice_summable (a : ℕ → ℕ → ℝ)
    (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k) (k : ℕ) :
    Summable (tensorGramJetPrice a k) := by
  apply summable_sum
  intro d _
  exact ((ha (d+1)).mul_of_nonneg (ha (k-d+1)) (ha0 _) (ha0 _)).mul_left _

private theorem scalar_product_omitted_le (a b : ℕ → ℝ)
    (ha : Summable a) (hb : Summable b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (s t : Finset ℕ) :
    (∑' p : {p : ℕ × ℕ // p ∉ s ×ˢ t}, a p.val.1 * b p.val.2) ≤
      (∑' i : {i // i ∉ s}, a i) * (∑' j, b j) +
        (∑ i ∈ s, a i) * (∑' j : {j // j ∉ t}, b j) := by
  have han : Summable fun i => ‖a i‖ := by
    simpa only [Real.norm_of_nonneg (ha0 _)] using ha
  have hbn : Summable fun i => ‖b i‖ := by
    simpa only [Real.norm_of_nonneg (hb0 _)] using hb
  simpa only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul,
    Real.norm_of_nonneg (ha0 _), Real.norm_of_nonneg (hb0 _),
    Real.norm_of_nonneg (mul_nonneg (ha0 _) (hb0 _)), one_mul] using
    bilinear_omitted_norms (ContinuousLinearMap.mul ℝ ℝ) a b han hbn s t

/-- The complete omitted price is bounded by actual tails in both slots.
This controls absolute mass before any cancellation in tensor coefficients. -/
theorem tensorGramJetPrice_omitted_le (a : ℕ → ℕ → ℝ)
    (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k)
    (k : ℕ) (s t : Finset ℕ) :
    (∑' p : {p : ℕ × ℕ // p ∉ s ×ˢ t}, tensorGramJetPrice a k p) ≤
      tensorGramTailPrice a k s t := by
  classical
  have hprod (d : ℕ) : Summable fun p : {p : ℕ × ℕ // p ∉ s ×ˢ t} =>
      a (d+1) p.val.1 * a (k-d+1) p.val.2 :=
    ((ha (d+1)).mul_of_nonneg (ha (k-d+1)) (ha0 _) (ha0 _)).subtype _
  have hterm (d : ℕ) : Summable fun p : {p : ℕ × ℕ // p ∉ s ×ˢ t} =>
      (k.choose d : ℝ) * (a (d+1) p.val.1 * a (k-d+1) p.val.2) :=
    (hprod d).mul_left _
  unfold tensorGramJetPrice tensorGramTailPrice
  rw [Summable.tsum_finsetSum (fun d _ => hterm d)]
  apply Finset.sum_le_sum
  intro d _
  rw [(hprod d).tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (scalar_product_omitted_le (a (d+1)) (a (k-d+1)) (ha _) (ha _)
      (ha0 _) (ha0 _) s t) (Nat.cast_nonneg _)

private theorem norm_hasSum_remainder_le {I Z : Type*} [NormedAddCommGroup Z] [CompleteSpace Z]
    (f : I → Z) (b : I → ℝ) {z : Z} (hf : HasSum f z) (hb : Summable b)
    (hbound : ∀ i, ‖f i‖ ≤ b i) (s : Finset I) :
    ‖z - ∑ i ∈ s, f i‖ ≤ ∑' i : {i // i ∉ s}, b i := by
  classical
  rw [← hf.tsum_eq, ← hf.summable.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  exact tsum_of_norm_bounded (hb.subtype _).hasSum (fun i => hbound i.val)

section Jets

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "Map" => X →L[ℝ] H
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
private local instance diffNorm : NormedAddCommGroup Map := inferInstance
private local instance diffSpace : NormedSpace ℝ Map := inferInstance
private local instance dualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm : NormedAddCommGroup (Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace : NormedSpace ℝ (Map →L[ℝ] Form) := inferInstance
private local instance doubleNorm : NormedAddCommGroup (Map →L[ℝ] Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- All original increment jets are priced; the resulting bound is on the
entire bilinear tensor, uniformly at every point of the observation buffer. -/
theorem tensorGramJet_le_explicit_price {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (a : ℕ → ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (hcost : ∀ k j y, y ∈ O → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a k j)
    (k : ℕ) (p : ℕ × ℕ) {y : X} (hy : y ∈ O) :
    ‖iteratedFDerivWithin ℝ k (chartGramTensor u p) O y‖ ≤ tensorGramJetPrice a k p := by
  rw [iteratedFDerivWithin_of_isOpen _ hO hy]
  apply (chartGramTensor_jet_le hO u hu p hy k).trans
  apply Finset.sum_le_sum
  intro d _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hcost _ _ _ hy) (hcost _ _ _ hy) (norm_nonneg _) (ha0 _ _))
    (Nat.cast_nonneg _)

/-- Every derivative of the complete ordered tensor sum has the corresponding
unconditional derivative series as its actual sum. -/
theorem tensorGramJet_hasSum {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (a : ℕ → ℕ → ℝ) (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k)
    (hcost : ∀ k j y, y ∈ O → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a k j)
    (k : ℕ) {y : X} (hy : y ∈ O) :
    HasSum (fun p => iteratedFDerivWithin ℝ k (chartGramTensor u p) O y)
      (iteratedFDerivWithin ℝ k (fun z => ∑' p, chartGramTensor u p z) O y) := by
  have hb (q : ℕ) : ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p z, z ∈ O →
      ‖iteratedFDeriv ℝ q (chartGramTensor u p) z‖ ≤ b p := by
    refine ⟨tensorGramJetPrice a q, tensorGramJetPrice_summable a ha ha0 q, ?_⟩
    intro p z hz
    simpa only [iteratedFDerivWithin_of_isOpen _ hO hz] using
      tensorGramJet_le_explicit_price hO u hu a ha0 hcost q p hz
  have h := ((smooth_tensorGramSeries hO u hu hb).2 k).tendsto_at hy
  change Tendsto (fun s : Finset (ℕ × ℕ) =>
    ∑ p ∈ s, iteratedFDerivWithin ℝ k (chartGramTensor u p) O y) atTop _
  convert h using 1
  funext s
  exact (iteratedFDerivWithin_fun_sum_apply hO.uniqueDiffOn hy
    (fun p _ => ((chartGramTensor_contDiffOn hO u hu p) y hy).of_le (by simp))).symm

/-- Quantitative all-order remainder estimate for every finite rectangle.
Both infinite early/late strips are present in the right-hand side. -/
theorem tensorGramSeries_jet_tail {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (a : ℕ → ℕ → ℝ) (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k)
    (hcost : ∀ k j y, y ∈ O → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a k j)
    (k : ℕ) (s t : Finset ℕ) {y : X} (hy : y ∈ O) :
    ‖iteratedFDerivWithin ℝ k (fun z => ∑' p, chartGramTensor u p z) O y -
      iteratedFDerivWithin ℝ k (fun z => ∑ p ∈ s ×ˢ t, chartGramTensor u p z) O y‖ ≤
      tensorGramTailPrice a k s t := by
  classical
  have hfin := iteratedFDerivWithin_fun_sum_apply hO.uniqueDiffOn hy
    (f := fun p => chartGramTensor u p) (u := s ×ˢ t) (i := k)
    (fun p _ => ((chartGramTensor_contDiffOn hO u hu p) y hy).of_le (by simp))
  rw [hfin]
  exact (norm_hasSum_remainder_le
    (fun p => iteratedFDerivWithin ℝ k (chartGramTensor u p) O y)
    (tensorGramJetPrice a k) (tensorGramJet_hasSum hO u hu a ha ha0 hcost k hy)
    (tensorGramJetPrice_summable a ha ha0 k)
    (fun p => tensorGramJet_le_explicit_price hO u hu a ha0 hcost k p hy)
    (s ×ˢ t)).trans (tensorGramJetPrice_omitted_le a ha ha0 k s t)

end Jets
end CriticalEmbedding.NewBatch09
