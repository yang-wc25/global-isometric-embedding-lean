import CriticalEmbedding.NewBatch09.Normal.FrameNormalStrain
import Mathlib.Data.Nat.Choose.Sum

/-! Weighted jets of the actual finite normal coefficient field.
Both the coefficient and the absolute normalized row are paid at the
same scale. The complete normalized mixed tensor is the output. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

variable {n p : ℕ} {ι : Type*}
local notation "X" => E n
local notation "V" => E p
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private local instance dualNorm : NormedAddCommGroup (X →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- Every scale power is split between derivatives of the coefficient and
of the already normalized absolute shape row. -/
theorem finite_normal_strain_weighted_jet_le
    (s : Finset ι) (μ : ℝ) (F : X → V) (c : ι → X → ℝ) (U : ι → X → V)
    {O : Set X} (hO : IsOpen O) (k : ℕ) (hF : ContDiffOn ℝ 2 F O)
    (hc : ∀ i ∈ s, ContDiffOn ℝ (max 1 k : ℕ) (c i) O)
    (hU : ∀ i ∈ s, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i ∈ s, ∀ y ∈ O,
      U i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ)
    (hrow : ∀ i ∈ s, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O)
    {x : X} (hx : x ∈ O) (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^k * ‖iteratedFDeriv ℝ k
      (fun y => μ⁻¹ • normalMixedTensor F (fun z => ∑ i ∈ s, c i z • U i z) y) x‖ ≤
      2 * ∑ i ∈ s, ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        (δ^d * ‖iteratedFDeriv ℝ d (c i) x‖) *
        (δ^(k-d) * ‖iteratedFDeriv ℝ (k-d) (normalizedNormalShapeRow μ F (U i)) x‖) := by
  refine (mul_le_mul_of_nonneg_left
    (finite_normal_strain_jet_le s μ F c U hO k hF hc hU hn hrow hx)
    (pow_nonneg hδ k)).trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdk : d ≤ k := by
    have := Finset.mem_range.mp hd
    omega
  have hsplit : δ^k = δ^d * δ^(k-d) := by rw [← pow_add, Nat.add_sub_of_le hdk]
  rw [hsplit]
  ring

/-- Two genuine weighted tables give a genuine whole-window weighted table
for the same actual normalized mixed tensor, at every grade through J. -/
theorem finite_normal_strain_weightedJetBound
    (s : Finset ι) (μ : ℝ) (F : X → V) (c : ι → X → ℝ) (U : ι → X → V)
    {O : Set X} (hO : IsOpen O) (J : ℕ) (hF : ContDiffOn ℝ 2 F O)
    (hc : ∀ i ∈ s, ContDiffOn ℝ (max 1 J : ℕ) (c i) O)
    (hU : ∀ i ∈ s, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i ∈ s, ∀ y ∈ O,
      U i y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ)
    (hrow : ∀ i ∈ s, ContDiffOn ℝ J (normalizedNormalShapeRow μ F (U i)) O)
    (δ : {r : ℝ // 0 < r}) (C R : ι → ℝ)
    (hC : ∀ i ∈ s, WeightedJetBound J δ O (c i) (C i))
    (hR : ∀ i ∈ s, WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i)) :
    WeightedJetBound J δ O
      (fun y => μ⁻¹ • normalMixedTensor F (fun z => ∑ i ∈ s, c i z • U i z) y)
      ((2 : ℝ)^(J + 1) * ∑ i ∈ s, C i * R i) := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, C i * R i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hC i hi).1 (hR i hi).1
  refine ⟨mul_nonneg (pow_nonneg (by norm_num) _) hsum_nonneg, ?_⟩
  intro k hk x hx
  have hck : ∀ i ∈ s, ContDiffOn ℝ (max 1 k : ℕ) (c i) O :=
    fun i hi => (hc i hi).of_le (by exact_mod_cast (max_le_max (le_refl 1) hk))
  have hrk : ∀ i ∈ s, ContDiffOn ℝ k (normalizedNormalShapeRow μ F (U i)) O :=
    fun i hi => (hrow i hi).of_le (by exact_mod_cast hk)
  have hbinom : (∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ)) = (2 : ℝ)^k := by
    exact_mod_cast Nat.sum_range_choose k
  have hsum (i : ι) :
      (∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * C i * R i) =
        (2 : ℝ)^k * (C i * R i) := by
    simp_rw [mul_assoc]
    rw [← Finset.sum_mul, hbinom]
  calc
    _ ≤ 2 * ∑ i ∈ s, ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) *
        ((δ : ℝ)^d * ‖iteratedFDeriv ℝ d (c i) x‖) *
        ((δ : ℝ)^(k-d) * ‖iteratedFDeriv ℝ (k-d)
          (normalizedNormalShapeRow μ F (U i)) x‖) :=
      finite_normal_strain_weighted_jet_le s μ F c U hO k hF hck hU hn hrk hx δ δ.property.le
    _ ≤ 2 * ∑ i ∈ s, ∑ d ∈ Finset.range (k + 1), (k.choose d : ℝ) * C i * R i := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro d hd
      have hdk : d ≤ k := by
        have := Finset.mem_range.mp hd
        omega
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((hC i hi).2 d (hdk.trans hk) x hx) (Nat.cast_nonneg _))
        ((hR i hi).2 (k-d) ((Nat.sub_le k d).trans hk) x hx)
        (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (hC i hi).1)
    _ = 2 * ∑ i ∈ s, (2 : ℝ)^k * (C i * R i) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      exact hsum i
    _ = (2 : ℝ)^(k + 1) * ∑ i ∈ s, C i * R i := by
      rw [← Finset.mul_sum, pow_succ]
      ring
    _ ≤ (2 : ℝ)^(J + 1) * ∑ i ∈ s, C i * R i :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk 1)) hsum_nonneg

end CriticalEmbedding.NewBatch09
