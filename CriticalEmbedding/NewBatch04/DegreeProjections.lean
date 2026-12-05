module

public import CriticalEmbedding.NewBatch04.CompactDiagonal
public import CriticalEmbedding.NewBatch04.HardyModel

/-! Actual bounded finite-rank homogeneous projections on the complete Hardy
coefficient Hilbert space. This is the holomorphic-degree part of the finite
block decomposition in manuscript lines 1753–1763. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

def hardyDegreeIndices (m k : ℕ) : Finset (HardyIndex m) := by
  classical
  have h : {α : HardyIndex m | degree α = k}.Finite :=
    (finite_degree_le k).subset (fun _ hα => le_of_eq hα)
  exact h.toFinset

@[simp] theorem mem_hardyDegreeIndices (m k : ℕ) (α : HardyIndex m) :
    α ∈ hardyDegreeIndices m k ↔ degree α = k := by
  classical
  simp [hardyDegreeIndices]

def hardyDegreeProjection (m k : ℕ) : HardySpace m →L[ℂ] HardySpace m :=
  finiteDiagonal (fun _ => 1) (hardyDegreeIndices m k)

@[simp] theorem hardyDegreeProjection_apply (k : ℕ) (x : HardySpace m)
    (α : HardyIndex m) :
    hardyDegreeProjection m k x α = if degree α = k then x α else 0 := by
  classical
  simp [hardyDegreeProjection]

theorem hardyDegreeProjection_single (k : ℕ) (α : HardyIndex m) (z : ℂ) :
    hardyDegreeProjection m k (lp.single 2 α z) =
      if degree α = k then lp.single 2 α z else 0 := by
  classical
  apply lp.ext
  funext β
  by_cases he : β = α
  · subst β
    by_cases h : degree α = k <;> simp [h]
  · by_cases h : degree α = k <;>
      simp [h, lp.single_apply, Pi.single_eq_of_ne he]

theorem finiteDimensional_range_hardyDegreeProjection (m k : ℕ) :
    FiniteDimensional ℂ (hardyDegreeProjection m k).toLinearMap.range :=
  finiteDimensional_range_finiteDiagonal _ _

theorem isCompactOperator_hardyDegreeProjection (m k : ℕ) :
    IsCompactOperator (hardyDegreeProjection m k) :=
  isCompactOperator_finiteDiagonal _ _

theorem hardyDegreeProjection_norm_le (m k : ℕ) :
    ‖hardyDegreeProjection m k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num)
  intro α
  by_cases h : degree α = k <;> simp [h]

theorem hardyDegreeProjection_adjoint (m k : ℕ) :
    (hardyDegreeProjection m k).adjoint = hardyDegreeProjection m k := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext α
  have h := (hardyDegreeProjection m k).adjoint_inner_right
    (lp.single 2 α (1 : ℂ)) x
  rw [hardyDegreeProjection_single] at h
  by_cases hα : degree α = k
  · simpa [hα, lp.inner_single_left, RCLike.inner_apply'] using h
  · simpa [hα, lp.inner_single_left, RCLike.inner_apply'] using h

theorem hardyDegreeProjection_comp (m k l : ℕ) :
    (hardyDegreeProjection m k).comp (hardyDegreeProjection m l) =
      if k = l then hardyDegreeProjection m k else 0 := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext α
  by_cases hkl : k = l
  · subst l
    by_cases hk : degree α = k <;> simp [ContinuousLinearMap.comp_apply, hk]
  · by_cases hk : degree α = k
    · simp [ContinuousLinearMap.comp_apply, hkl, hk]
    · simp [ContinuousLinearMap.comp_apply, hkl, hk]

theorem hardyDegreeProjection_comp_self (m k : ℕ) :
    (hardyDegreeProjection m k).comp (hardyDegreeProjection m k) =
      hardyDegreeProjection m k := by
  simp [hardyDegreeProjection_comp]

/-- The actual coordinate projections jointly detect vectors in the completion. -/
theorem forall_hardyDegreeProjection_eq_zero_iff (x : HardySpace m) :
    (∀ k, hardyDegreeProjection m k x = 0) ↔ x = 0 := by
  constructor
  · intro h
    apply lp.ext
    funext α
    have hα := congrArg (fun y : HardySpace m => y α) (h (degree α))
    simpa using hα
  · rintro rfl k
    exact map_zero _

theorem hardyDegreeProjection_shift (j : Fin m) (k : ℕ) :
    (hardyDegreeProjection m (k + 1)).comp (hardyShift j) =
      (hardyShift j).comp (hardyDegreeProjection m k) := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    hardyDegreeProjection_single, hardyShift_single, degree_raise]
  by_cases h : degree α = k
  · simp [h, hardyShift_single]
  · simp [h]

theorem hardyDegreeProjection_adjoint_shift (j : Fin m) (k : ℕ) :
    (hardyDegreeProjection m k).comp (hardyShift j).adjoint =
      (hardyShift j).adjoint.comp (hardyDegreeProjection m (k + 1)) := by
  simpa only [ContinuousLinearMap.adjoint_comp, hardyDegreeProjection_adjoint] using
    (congrArg (fun T : HardySpace m →L[ℂ] HardySpace m => T.adjoint)
      (hardyDegreeProjection_shift j k)).symm

theorem hardyDegreeProjection_zero_shift (j : Fin m) :
    (hardyDegreeProjection m 0).comp (hardyShift j) = 0 := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro α
  apply ContinuousLinearMap.ext
  intro z
  simp [ContinuousLinearMap.comp_apply, hardyShift_single, hardyDegreeProjection_single,
    degree_raise]

theorem hardyShift_adjoint_degreeZero (j : Fin m) :
    (hardyShift j).adjoint.comp (hardyDegreeProjection m 0) = 0 := by
  simpa only [ContinuousLinearMap.adjoint_comp, hardyDegreeProjection_adjoint,
    map_zero] using
    congrArg (fun T : HardySpace m →L[ℂ] HardySpace m => T.adjoint)
      (hardyDegreeProjection_zero_shift j)

end CriticalEmbedding.NewBatch04
