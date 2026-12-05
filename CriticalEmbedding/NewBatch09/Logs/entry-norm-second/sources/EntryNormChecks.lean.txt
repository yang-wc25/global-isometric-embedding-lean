import CriticalEmbedding.NewBatch09.Normal.ShapeEntryReserve
import CriticalEmbedding.NewBatch09.Normal.ShapeFloorCoefficients

/-! Independent checks of the original curried operator norm and the
full Euclidean reading, including a genuinely nonsymmetric form. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 120000

namespace CriticalEmbedding.NewBatch09

open Installation

private local instance checkDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance checkDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance checkFormNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance checkFormSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- The reading operator itself has norm zero in dimension zero. -/
example : ‖bilinearEntries 0‖ = 0 := by
  simpa only [Nat.cast_zero, Real.sqrt_zero] using norm_bilinearEntries 0

/-- Read the off-diagonal rank-one form (v,w) ↦ v₀ w₁ in both orders. -/
example :
    let T : E 2 →L[ℝ] E 2 →L[ℝ] ℝ :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).smulRight (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)
    bilinearEntries 2 T (0, 1) = 1 ∧ bilinearEntries 2 T (1, 0) = 0 := by
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 ∧
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
  norm_num [EuclideanSpace.single, PiLp.single_apply]

/-- The generic numerical transport acts on the precise physical synthesis,
with its unchanged coefficients, map, columns, observation point and floor. -/
example {n p q : ℕ} (μ : ℝ) (F : E n → E p) (U : Fin q → E n → E p)
    (x : E n) (B a : ℝ) (hS : normalRowSynthesis μ F U x ∈ FirstJetClass.firstJets B a) :
    normalRowEntryMap μ F U x ∈ FirstJetClass.firstJets (Real.sqrt (n : ℝ) * B) a :=
  bilinearEntries_comp_mem_firstJets n (normalRowSynthesis μ F U x) B a hS

#check @norm_bilinearEntries_sq
#check @norm_bilinearEntries_le
#check @norm_le_bilinearEntries
#check @norm_bilinearEntries
#check @bilinearEntries_comp_mem_firstJets
#check @inImageNormalCoefficient_weightedJetBound_of_shape_floor

#print axioms _root_.OrthonormalBasis.norm_dual
#print axioms _root_.innerSL_apply_norm
#print axioms CriticalEmbedding.Installation.FirstJetClass.firstJets
#print axioms inImageNormalCoefficient_weightedJetBound
#print axioms norm_bilinearEntries_sq
#print axioms norm_bilinearEntries_le
#print axioms norm_le_bilinearEntries
#print axioms norm_bilinearEntries
#print axioms bilinearEntries_comp_mem_firstJets
#print axioms inImageNormalCoefficient_weightedJetBound_of_shape_floor

end CriticalEmbedding.NewBatch09
