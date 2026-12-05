import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch09.GramOperators

/-! The material position pays for its full differential and the Gram of
that differential on the same observation set and at the same scale. -/

noncomputable section
open Set CriticalEmbedding.Installation.NativeAccelerationJets
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {D V : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private local instance velocityNorm : NormedAddCommGroup (D →L[ℝ] V) := inferInstance
private local instance velocitySpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup (D →L[ℝ] D →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ (D →L[ℝ] D →L[ℝ] ℝ) := inferInstance

/-- A position table through J+1 gives the velocity table through J with
one inverse power of the material scale. Applying the ordered Gram to this
same velocity retains the complete tensor in both slots. -/
theorem velocity_selfGram_jetBudget (N : D → V) {O S : Set D}
    (hO : IsOpen O) (hSO : S ⊆ O) (J : ℕ) (δ : {r : ℝ // 0 < r}) {P : ℝ}
    (hP : JetBudget (J + 1) δ O S N P) :
    JetBudget J δ O S (fderiv ℝ N) (P / (δ : ℝ)) ∧
      JetBudget J δ O S (fun x => orderedGram (fderiv ℝ N x) (fderiv ℝ N x))
        (2^J * (P / (δ : ℝ))^2) := by
  have hv : JetBudget J δ O S (fderiv ℝ N) (P / (δ : ℝ)) := by
    refine ⟨hP.1.fderiv_of_isOpen hO (by simp), div_nonneg hP.2.1 δ.property.le, ?_⟩
    intro j hj x hx
    rw [norm_iteratedFDeriv_fderiv, le_div_iff₀ δ.property]
    calc
      _ = (δ : ℝ)^(j+1) * ‖iteratedFDeriv ℝ (j+1) N x‖ := by rw [pow_succ]; ring
      _ ≤ P := hP.2.2 (j + 1) (Nat.succ_le_succ hj) x hx
  refine ⟨hv, ?_⟩
  simpa only [pow_two, mul_assoc] using
    JetBudget.bilinear hO hSO (orderedGram (X := D) (H := V)) norm_orderedGram_le_one hv hv

end CriticalEmbedding.NewBatch09
