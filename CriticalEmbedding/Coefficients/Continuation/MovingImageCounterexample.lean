module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! A pointwise rank strictly above ninety percent of the current image
dimension need not yield a fixed positive nineteenth eigenvalue on a compact
parameter interval. This checks a proposed compactness inference at manuscript
1322–1335 and 1465–1471. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation.MovingImage

open Set Matrix

def imageWeights (s : ℝ) (i : Fin 20) : ℝ := if i.val < 19 then 1 else s

def formWeights (s : ℝ) (i : Fin 20) : ℝ :=
  if i.val < 18 then 1 else if i.val < 19 then s else 0

noncomputable def imageMatrix (s : ℝ) : Matrix (Fin 20) (Fin 20) ℝ := diagonal (imageWeights s)

noncomputable def formMatrix (s : ℝ) : Matrix (Fin 20) (Fin 20) ℝ := diagonal (formWeights s)

noncomputable def currentImage (s : ℝ) := LinearMap.range (imageMatrix s).mulVecLin

private theorem rank_diagonal_prefix (w : Fin 20 → ℝ) (k : ℕ) (hk : k ≤ 20)
    (hw : ∀ i, w i ≠ 0 ↔ i.val < k) : (diagonal w).rank = k := by
  classical
  rw [Matrix.rank_diagonal]
  let e : {i // w i ≠ 0} ≃ Fin k := {
    toFun := fun i => ⟨i.val.val, (hw i.val).mp i.property⟩
    invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hk⟩, (hw _).mpr j.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin k)

private theorem form_mul_image (s : ℝ) : formMatrix s * imageMatrix s = formMatrix s := by
  rw [formMatrix, imageMatrix, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i.val < 18
  · have hi' : i.val < 19 := by omega
    simp [formWeights, imageWeights, hi, hi']
  · by_cases hi' : i.val < 19 <;> simp [formWeights, imageWeights, hi, hi']

theorem matrixFamilyContinuous : Continuous imageMatrix ∧ Continuous formMatrix := by
  constructor
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < 19 <;> simp [imageMatrix, imageWeights, hi, continuous_const] <;> exact continuous_id
    · simp [imageMatrix, Matrix.diagonal_apply_ne _ hij, continuous_const]
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < 18 <;> by_cases hi' : i.val < 19 <;>
        simp [formMatrix, formWeights, hi, hi', continuous_const] <;> exact continuous_id
    · simp [formMatrix, Matrix.diagonal_apply_ne _ hij, continuous_const]

/-- The dimensions of the actual basic image and the range of the symmetric
operator restricted to that image, including the rank-drop parameter. -/
theorem movingImageRanks (s : ℝ) :
    Module.finrank ℝ (currentImage s) = (if s = 0 then 19 else 20) ∧
      Module.finrank ℝ (LinearMap.range ((formMatrix s).mulVecLin.domRestrict (currentImage s))) =
        (if s = 0 then 18 else 19) := by
  classical
  have hres : LinearMap.range ((formMatrix s).mulVecLin.domRestrict (currentImage s)) =
      LinearMap.range (formMatrix s).mulVecLin := by
    rw [currentImage, LinearMap.range_domRestrict, ← LinearMap.range_comp,
      ← Matrix.mulVecLin_mul, form_mul_image]
  rw [hres]
  change (diagonal (imageWeights s)).rank = _ ∧ (diagonal (formWeights s)).rank = _
  by_cases hs : s = 0
  · rw [if_pos hs, if_pos hs]
    constructor
    · apply rank_diagonal_prefix _ _ (by decide)
      intro i
      by_cases h : i.val < 19 <;> simp [imageWeights, h, hs]
    · apply rank_diagonal_prefix _ _ (by decide)
      intro i
      by_cases h : i.val < 18 <;> simp [formWeights, h, hs]
  · rw [if_neg hs, if_neg hs]
    constructor
    · apply rank_diagonal_prefix _ _ (by decide)
      intro i
      by_cases h : i.val < 19 <;> simp [imageWeights, h, hs, i.isLt]
    · apply rank_diagonal_prefix _ _ (by decide)
      intro i
      by_cases h : i.val < 18
      · have h' : i.val < 19 := by omega
        simp [formWeights, h, h']
      · by_cases h' : i.val < 19 <;> simp [formWeights, h, h', hs]

theorem strictNinetyPercentAtEveryParameter (s : ℝ) :
    9 * Module.finrank ℝ (currentImage s) <
      10 * Module.finrank ℝ (LinearMap.range ((formMatrix s).mulVecLin.domRestrict (currentImage s))) := by
  rw [(movingImageRanks s).1, (movingImageRanks s).2]
  by_cases h : s = 0 <;> simp [h]

/-- A coordinate unit vector in the current image has eigenvalue strictly
between zero and any proposed uniform floor at a point of the compact interval. -/
theorem arbitrarilySmallPositiveEigenvalue (κ : ℝ) (hκ : 0 < κ) :
    ∃ s ∈ Icc (0 : ℝ) 1, 0 < s ∧ s < κ ∧ ∃ v ∈ currentImage s,
      ‖v‖ = 1 ∧ (formMatrix s).mulVecLin v = s • v ∧ ‖(formMatrix s).mulVecLin v‖ = s := by
  let s := min (κ / 2) (1 / 2)
  have hpos : 0 < s := lt_min (half_pos hκ) (by norm_num)
  have hone : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hsmall : s < κ := (min_le_left _ _).trans_lt (half_lt_self hκ)
  let v : Fin 20 → ℝ := Pi.single (18 : Fin 20) (1 : ℝ)
  have hi : (imageMatrix s).mulVecLin v = v := by
    rw [Matrix.mulVecLin_apply, imageMatrix]
    simpa [v, imageWeights] using Matrix.diagonal_mulVec_single (imageWeights s) (18 : Fin 20) (1 : ℝ)
  have hei : (formMatrix s).mulVecLin v = s • v := by
    rw [Matrix.mulVecLin_apply, formMatrix]
    calc
      _ = Pi.single (18 : Fin 20) s := by
        simpa [v, formWeights] using Matrix.diagonal_mulVec_single (formWeights s) (18 : Fin 20) (1 : ℝ)
      _ = s • v := by simpa [v, smul_eq_mul] using Pi.single_smul' (18 : Fin 20) s (1 : ℝ)
  have hn : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  refine ⟨s, ⟨hpos.le, hone⟩, hpos, hsmall, v, ⟨v, hi⟩, hn, hei, ?_⟩
  rw [hei, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hpos, mul_one]

/-- The strictly positive eigenvalues of the restricted operator have
no uniform positive floor over the compact parameter interval. -/
theorem noUniformPositiveEigenvalueFloor :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ eigenvalue : ℝ, 0 < eigenvalue → ∀ v ∈ currentImage s,
      ‖v‖ = 1 → (formMatrix s).mulVecLin v = eigenvalue • v → κ ≤ eigenvalue := by
  rintro ⟨κ, hκ, hfloor⟩
  obtain ⟨s, hs, hpos, hsmall, v, hv, hunit, heigen, _⟩ := arbitrarilySmallPositiveEigenvalue κ hκ
  exact (not_le_of_gt hsmall) (hfloor s hs s hpos v hv hunit heigen)

#print axioms matrixFamilyContinuous
#print axioms movingImageRanks
#print axioms strictNinetyPercentAtEveryParameter
#print axioms arbitrarilySmallPositiveEigenvalue
#print axioms noUniformPositiveEigenvalueFloor

end CriticalEmbedding.Coefficients.Continuation.MovingImage
