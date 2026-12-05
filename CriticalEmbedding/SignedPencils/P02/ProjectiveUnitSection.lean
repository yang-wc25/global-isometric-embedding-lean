import CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover

namespace CriticalEmbedding.SignedPencils.P02

open Set Module Metric
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Orthogonally project a fixed vector to the parameter line. This vector
is independent of the choice of sign of its unit representative. -/
noncomputable def projectiveLineVector (w : V) : ProjectiveTestPlane V → V :=
  Quotient.lift (fun u => ⟪w, u.val⟫ • u.val) (by
    rintro u v (rfl | rfl)
    · rfl
    · simp)

theorem continuous_projectiveLineVector (w : V) : Continuous (projectiveLineVector w) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((continuous_const.inner continuous_subtype_val).smul continuous_subtype_val)

def projectiveUnitChart (w : V) : Set (ProjectiveTestPlane V) :=
  {x | projectiveLineVector w x ≠ 0}

theorem isOpen_projectiveUnitChart (w : V) : IsOpen (projectiveUnitChart w) :=
  isOpen_ne_fun (continuous_projectiveLineVector w) continuous_const

theorem mem_projectiveUnitChart_self (u : sphere (0 : V) 1) :
    Quotient.mk (antipodalSetoid V) u ∈ projectiveUnitChart u.val := by
  change ⟪u.val, u.val⟫ • u.val ≠ 0
  simp [ne_zero_of_mem_unit_sphere]

/-- A continuous unit lift of the parameter line on the chart determined
by a non-orthogonal vector `w`. -/
noncomputable def projectiveUnitSection (w : V) (x : projectiveUnitChart w) : sphere (0 : V) 1 :=
  let p := projectiveLineVector w x.val
  ⟨‖p‖⁻¹ • p, by
    have h : p ≠ 0 := x.property
    simp [norm_smul, h]⟩

theorem continuous_projectiveUnitSection (w : V) : Continuous (projectiveUnitSection w) := by
  apply Continuous.subtype_mk
  have h := (continuous_projectiveLineVector w).comp
    (continuous_subtype_val : Continuous (Subtype.val : projectiveUnitChart w → _))
  exact (h.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul h

theorem projectiveUnitSection_represents (w : V) (x : projectiveUnitChart w) :
    Quotient.mk (antipodalSetoid V) (projectiveUnitSection w x) = x.val := by
  rcases x with ⟨x,hx⟩
  induction x using Quotient.inductionOn with | _ u =>
  let t : ℝ := ⟪w, u.val⟫
  change t • u.val ≠ 0 at hx
  have ht : t ≠ 0 := by
    intro h
    exact hx (by rw [h, zero_smul])
  apply projectiveTestPlaneEquiv.injective
  change Projectivization.mk ℝ (‖t • u.val‖⁻¹ • (t • u.val)) _ = Projectivization.mk ℝ u.val _
  apply (Projectivization.mk_eq_mk_iff ..).mpr
  exact ⟨Units.mk0 (‖t • u.val‖⁻¹ * t) (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) ht),
    (smul_smul _ _ _).symm⟩

theorem exists_local_projectiveUnitSection (x : ProjectiveTestPlane V) :
    ∃ U : Set (ProjectiveTestPlane V), IsOpen U ∧ x ∈ U ∧
      ∃ s : U → sphere (0 : V) 1, Continuous s ∧
        ∀ y, Quotient.mk (antipodalSetoid V) (s y) = y.val := by
  induction x using Quotient.inductionOn with | _ u =>
  exact ⟨projectiveUnitChart u.val, isOpen_projectiveUnitChart u.val, mem_projectiveUnitChart_self u,
    projectiveUnitSection u.val, continuous_projectiveUnitSection u.val,
    projectiveUnitSection_represents u.val⟩

#print axioms exists_local_projectiveUnitSection

end CriticalEmbedding.SignedPencils.P02
