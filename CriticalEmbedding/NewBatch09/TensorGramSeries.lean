import CriticalEmbedding.NewBatch09.ChartGramSeries
import CriticalEmbedding.NewBatch09.GramOperators
import CriticalEmbedding.NewBatch09.RectangularLimits

/-! The complete bilinear Gram tensor, with its actual operator-norm jets.
All estimates concern the same derivative operators as the scalar evaluations.
The two tangent slots are retained as part of the tensor-valued series.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology ContDiff

namespace CriticalEmbedding.NewBatch09

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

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

/-- The two physical differentials form an actual continuous bilinear tensor. -/
def chartGramTensor (u : ℕ → X → H) (p : ℕ × ℕ) (x : X) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  orderedGram (fderiv ℝ (u p.1) x) (fderiv ℝ (u p.2) x)

@[simp] theorem chartGramTensor_apply (u : ℕ → X → H) (p : ℕ × ℕ) (x v w : X) :
    chartGramTensor u p x v w = chartGramPair u v w p x := rfl

/-- Smoothness is proved for the full tensor before its jets are estimated. -/
theorem chartGramTensor_contDiffOn {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (p : ℕ × ℕ) :
    ContDiffOn ℝ ∞ (chartGramTensor u p) O := by
  have hA := (hu p.1).fderiv_of_isOpen hO (m := ∞) (by simp)
  have hB := (hu p.2).fderiv_of_isOpen hO (m := ∞) (by simp)
  exact ((orderedGram (X := X) (H := H)).contDiff.comp_contDiffOn hA).clm_apply hB

/-- The binomial Leibniz estimate holds in the norm of the complete tensor.
No basis, component count, or separate hypothesis on scalar slots is used. -/
theorem chartGramTensor_jet_le {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (p : ℕ × ℕ) {x : X} (hx : x ∈ O) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (chartGramTensor u p) x‖ ≤
      ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ‖iteratedFDeriv ℝ (d + 1) (u p.1) x‖ *
        ‖iteratedFDeriv ℝ (k - d + 1) (u p.2) x‖ := by
  have hA := (hu p.1).fderiv_of_isOpen hO (m := ∞) (by simp)
  have hB := (hu p.2).fderiv_of_isOpen hO (m := ∞) (by simp)
  have h := (orderedGram (X := X) (H := H)).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    hA hB hO.uniqueDiffOn hx (n := k) (by simp) norm_orderedGram_le_one
  change ‖iteratedFDeriv ℝ k (fun y =>
    orderedGram (fderiv ℝ (u p.1) y) (fderiv ℝ (u p.2) y)) x‖ ≤ _
  simpa only [iteratedFDerivWithin_of_isOpen _ hO hx,
    norm_iteratedFDeriv_fderiv] using h

/-- Actual derivative costs of the original increments produce an absolutely
summable majorant for the full tensor jets on the entire ordered product index. -/
theorem tensorGramJetMajorant {O K : Set X} (hO : IsOpen O) (hKO : K ⊆ O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (a : ℕ → ℕ → ℝ) (ha : ∀ k, Summable (a k)) (ha0 : ∀ k, 0 ≤ a k)
    (hcost : ∀ k j y, y ∈ K → ‖iteratedFDeriv ℝ k (u j) y‖ ≤ a k j) (k : ℕ) :
    ∃ b : ℕ × ℕ → ℝ, Summable b ∧ 0 ≤ b ∧ ∀ p y, y ∈ K →
      ‖iteratedFDeriv ℝ k (chartGramTensor u p) y‖ ≤ b p := by
  let b (p : ℕ × ℕ) := ∑ d ∈ Finset.range (k + 1),
    (k.choose d : ℝ) * (a (d + 1) p.1 * a (k - d + 1) p.2)
  have hs : Summable b := by
    apply summable_sum
    intro d _
    exact ((ha (d + 1)).mul_of_nonneg (ha (k - d + 1)) (ha0 _) (ha0 _)).mul_left _
  refine ⟨b, hs, ?_, ?_⟩
  · intro p
    apply Finset.sum_nonneg
    intro d _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha0 _ _) (ha0 _ _))
  · intro p y hy
    apply (chartGramTensor_jet_le hO u hu p (hKO hy) k).trans
    apply Finset.sum_le_sum
    intro d _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hcost _ _ _ hy) (hcost _ _ _ hy) (norm_nonneg _) (ha0 _ _))
      (Nat.cast_nonneg _)

/-- The complete tensor sum is smooth, and every true tensor jet of its finite
ordered sums converges uniformly to the corresponding jet of that same sum. -/
theorem smooth_tensorGramSeries {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (chartGramTensor u p) y‖ ≤ b p) :
    ContDiffOn ℝ ∞ (fun y => ∑' p, chartGramTensor u p y) O ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun (s : Finset (ℕ × ℕ)) =>
        iteratedFDerivWithin ℝ k (fun y => ∑ p ∈ s, chartGramTensor u p y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' p, chartGramTensor u p y) O) atTop O :=
  smooth_productSeries hO (chartGramTensor u) (chartGramTensor_contDiffOn hO u hu) hb

/-- A reference row, a reference column, or an injectively enumerated family
of ordered interactions converges in every full tensor jet norm. -/
theorem smooth_tensorGramSubseries {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (chartGramTensor u p) y‖ ≤ b p)
    (row : ℕ → ℕ × ℕ) (hinj : Function.Injective row) :
    let f := fun j => chartGramTensor u (row j)
    ContDiffOn ℝ ∞ (fun y => ∑' j, f j y) O ∧ ∀ k : ℕ,
      TendstoUniformlyOn (fun N => iteratedFDerivWithin ℝ k
        (fun y => ∑ j ∈ Finset.range N, f j y) O)
        (iteratedFDerivWithin ℝ k (fun y => ∑' j, f j y) O) atTop O :=
  smooth_productSubseries hO (chartGramTensor u) (chartGramTensor_contDiffOn hO u hu) hb row hinj

/-- The actual same-stage square prefixes inherit full tensor convergence. -/
theorem tensorGram_squarePrefix_convergence {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O)
    (hb : ∀ k : ℕ, ∃ b : ℕ × ℕ → ℝ, Summable b ∧ ∀ p y, y ∈ O →
      ‖iteratedFDeriv ℝ k (chartGramTensor u p) y‖ ≤ b p) (k : ℕ) :
    TendstoUniformlyOn (fun N : ℕ => iteratedFDerivWithin ℝ k
      (fun y => ∑ p ∈ Finset.range N ×ˢ Finset.range N, chartGramTensor u p y) O)
      (iteratedFDerivWithin ℝ k (fun y => ∑' p, chartGramTensor u p y) O) atTop O :=
  uniform_squarePrefixes _ _ _ ((smooth_tensorGramSeries hO u hu hb).2 k)

/-- The complete ordered tensor sum is the Gram of the actual differential
of the same correction sum, with no independent derivative-limit assumption. -/
theorem tensorGramSeries_eq [CompleteSpace H] {O : Set X} (hO : IsOpen O)
    (u : ℕ → X → H) (hu : ∀ j, ContDiffOn ℝ ∞ (u j) O) (t : ℕ → ℝ) (ht : Summable t)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ y ∈ O,
      ‖iteratedFDerivWithin ℝ k (u j) O y‖ ≤ C * t j) {y : X} (hy : y ∈ O) :
    (∑' p, chartGramTensor u p y) =
      orderedGram (fderiv ℝ (fun z => ∑' j, u j z) y)
        (fderiv ℝ (fun z => ∑' j, u j z) y) := by
  obtain ⟨hs, heq⟩ := chartDerivativeSeries hO u hu t ht hb hy
  rw [heq]
  exact bilinear_tsum orderedGram (fun j => fderiv ℝ (u j) y)
    (fun j => fderiv ℝ (u j) y) hs hs

end CriticalEmbedding.NewBatch09
