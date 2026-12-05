import CriticalEmbedding.NewBatch09.BilinearSeries
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Ordered Gram tensors of actual linear derivative operators. Cross terms are
kept separately because their values need not agree at a fixed ordered pair of
tangent vectors. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace CriticalEmbedding.NewBatch09

variable {ι X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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

private local instance formNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm : NormedAddCommGroup (Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace : NormedSpace ℝ (Map →L[ℝ] Form) := inferInstance
private local instance doubleNorm : NormedAddCommGroup (Map →L[ℝ] Map →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Pull the real inner product back through two independently specified
derivative operators, retaining the order of the tangent arguments. -/
def orderedGram : (X →L[ℝ] H) →L[ℝ] (X →L[ℝ] H) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ :=
  (ContinuousLinearMap.precompR X (ContinuousLinearMap.precompR X (innerSL ℝ (E := H))).flip).flip

@[simp] theorem orderedGram_apply (A D : X →L[ℝ] H) (v w : X) :
    orderedGram A D v w = inner ℝ (A v) (D w) := rfl

theorem norm_orderedGram_le_one : ‖orderedGram (X := X) (H := H)‖ ≤ 1 := by
  unfold orderedGram
  rw [ContinuousLinearMap.opNorm_flip]
  apply (ContinuousLinearMap.norm_precompR_le _ _).trans
  rw [ContinuousLinearMap.opNorm_flip]
  exact (ContinuousLinearMap.norm_precompR_le _ _).trans (norm_innerSL_le ℝ)

/-- Full finite expansion in the normed space of bilinear forms, including the
two reference--increment pairings and the whole square of increment pairs. -/
theorem gram_prefix_expansion (A : X →L[ℝ] H) (D : ι → X →L[ℝ] H) (s : Finset ι) :
    orderedGram (A + ∑ i ∈ s, D i) (A + ∑ i ∈ s, D i) =
      orderedGram A A + (∑ i ∈ s, (orderedGram A (D i) + orderedGram (D i) A)) +
        ∑ p ∈ s ×ˢ s, orderedGram (D p.1) (D p.2) := by
  classical
  rw [bilinear_rectangle orderedGram D D s s]
  simp only [map_add, _root_.add_apply, map_sum, _root_.sum_apply, Finset.sum_add_distrib]
  abel

/-- The mixed terms are absolutely summable in operator norm. -/
theorem gram_mixed_norm_summable (A : X →L[ℝ] H) (D : ι → X →L[ℝ] H)
    (hD : Summable fun i => ‖D i‖) :
    Summable fun i => ‖orderedGram A (D i) + orderedGram (D i) A‖ := by
  let B := orderedGram (X := X) (H := H)
  have h₁ : Summable fun i => ‖B A (D i)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (B A).le_opNorm (D i))
      (hD.mul_left ‖B A‖)
  have h₂ : Summable fun i => ‖B (D i) A‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => (B.flip A).le_opNorm (D i))
      (hD.mul_left ‖B.flip A‖)
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_add_le _ _) (h₁.add h₂)

private theorem expanded_bilinear_series {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (B : Y →L[ℝ] Y →L[ℝ] Z) (A : Y) (D : ι → Y)
    (hD : Summable fun i => ‖D i‖) :
    B (A + ∑' i, D i) (A + ∑' i, D i) =
      B A A + (∑' i, (B A (D i) + B (D i) A)) + ∑' p : ι × ι, B (D p.1) (D p.2) := by
  have h₁ : Summable fun i => B A (D i) := (B A).summable hD.of_norm
  have h₂ : Summable fun i => B (D i) A := (B.flip A).summable hD.of_norm
  rw [h₁.tsum_add h₂, bilinear_tsum B D D hD hD, ← (B A).map_tsum hD.of_norm]
  have hflip : (∑' i, B (D i) A) = B (∑' i, D i) A :=
    ((B.flip A).map_tsum hD.of_norm).symm
  rw [hflip]
  simp only [map_add, _root_.add_apply]
  abel

variable [CompleteSpace H]

private local instance diffComplete : CompleteSpace Map := inferInstance
private local instance dualComplete : CompleteSpace (X →L[ℝ] ℝ) := inferInstance
private local instance formComplete : CompleteSpace Form := inferInstance

/-- Absolute convergence of the full ordered family and its identification
with the Gram of the same absolute series including the fixed initial map. -/
theorem gram_series_expansion (A : X →L[ℝ] H) (D : ι → X →L[ℝ] H)
    (hD : Summable fun i => ‖D i‖) :
    orderedGram (A + ∑' i, D i) (A + ∑' i, D i) =
      orderedGram A A + (∑' i, (orderedGram A (D i) + orderedGram (D i) A)) +
        ∑' p : ι × ι, orderedGram (D p.1) (D p.2) :=
  expanded_bilinear_series orderedGram A D hD

end CriticalEmbedding.NewBatch09
