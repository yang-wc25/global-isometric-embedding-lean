import CriticalEmbedding.SignedPencils.P02.SingularValueContinuity
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.LinearAlgebra.Projectivization.Basic

namespace CriticalEmbedding.SignedPencils.P02

open Set Metric Module Topology

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The equivalence relation on the unit sphere identifying the two unit
vectors on each real line. -/
def antipodalSetoid : Setoid (sphere (0 : V) 1) where
  r x y := x = y ∨ x = -y
  iseqv := ⟨fun _ => Or.inl rfl, by
    rintro x y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (neg_neg _).symm, by
    rintro x y z (rfl | rfl) (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)⟩

/-- The sphere-quotient topological model of the projective test plane. -/
abbrev ProjectiveTestPlane := Quotient (antipodalSetoid V)

variable {V}

/-- The underlying points of the sphere quotient are exactly the real lines
of the algebraic projectivization. -/
noncomputable def projectiveTestPlaneEquiv :
    ProjectiveTestPlane V ≃ Projectivization ℝ V := by
  let f : ProjectiveTestPlane V → Projectivization ℝ V := Quotient.lift
    (fun u => Projectivization.mk ℝ u.val (ne_zero_of_mem_unit_sphere u)) (by
      rintro u v (rfl | rfl)
      · rfl
      · apply (Projectivization.mk_eq_mk_iff ..).mpr
        exact ⟨-1, by simp⟩)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ u =>
    induction y using Quotient.inductionOn with | _ v =>
    intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ..).mp h
    change (a : ℝ) • v.val = u.val at ha
    have hnorm := congrArg norm ha
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hnorm
    apply Quotient.sound
    change u = v ∨ u = -v
    rcases eq_or_eq_neg_of_abs_eq (hnorm.trans (abs_one.symm)) with h | h
    · left
      exact Subtype.ext (by simpa [h] using ha.symm)
    · right
      exact Subtype.ext (by simpa [h] using ha.symm)
  · intro y
    let v := y.rep
    have hv : v ≠ 0 := y.rep_nonzero
    let u : sphere (0 : V) 1 := ⟨‖v‖⁻¹ • v, by
      simp [norm_smul, hv]⟩
    refine ⟨Quotient.mk _ u, ?_⟩
    change Projectivization.mk ℝ u.val _ = y
    rw [← y.mk_rep]
    apply (Projectivization.mk_eq_mk_iff ..).mpr
    exact ⟨Units.mk0 ‖v‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr hv)), rfl⟩

omit [NormedSpace ℝ V] in
theorem projectiveQuotientOpen :
    IsOpenQuotientMap (Quotient.mk (antipodalSetoid V)) := by
  apply IsOpenQuotientMap.of_isOpenMap_isQuotientMap _ isQuotientMap_quotient_mk'
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  suffices (Quotient.mk (antipodalSetoid V)) ⁻¹' ((Quotient.mk _) '' U) =
      U ∪ Neg.neg ⁻¹' U by
    change IsOpen ((Quotient.mk (antipodalSetoid V)) ⁻¹' ((Quotient.mk _) '' U))
    rw [this]
    exact hU.union (hU.preimage continuous_neg)
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases (Quotient.exact h : y = x ∨ y = -x) with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨-x, hx, Quotient.sound (Or.inr rfl : -x = x ∨ -x = -x)⟩

instance projectiveTestPlaneT2 : T2Space (ProjectiveTestPlane V) := by
  apply (t2Space_iff_of_isOpenQuotientMap projectiveQuotientOpen).mpr
  have h₁ : IsClosed {p : sphere (0 : V) 1 × sphere (0 : V) 1 | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd
  have h₂ : IsClosed {p : sphere (0 : V) 1 × sphere (0 : V) 1 | p.1 = -p.2} :=
    isClosed_eq continuous_fst continuous_snd.neg
  convert h₁.union h₂ using 1
  ext p
  exact Quotient.eq

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem singularValues_neg (T : E →ₗ[ℝ] F) : (-T).singularValues = T.singularValues := by
  ext i
  by_cases hi : i < finrank ℝ E
  · rw [(-T).singularValues_of_lt rfl hi, T.singularValues_of_lt rfl hi]
    congr 1
    have he := ((-T).isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
      rfl T.isSymmetric_adjoint_comp_self rfl).mpr (by simp)
    exact congrFun he _
  · simp [(-T).singularValues_of_finrank_le (le_of_not_gt hi),
      T.singularValues_of_finrank_le (le_of_not_gt hi)]

variable (A : V →L[ℝ] (E →L[ℝ] F))

/-- The singular values of the actual homogeneous pencil descend to real
projective space, because changing the unit representative changes its sign. -/
noncomputable def projectiveSingularValue (i : ℕ) : ProjectiveTestPlane V → ℝ :=
  Quotient.lift (fun u => (A u.val).toLinearMap.singularValues i) (by
    rintro u v (rfl | rfl)
    · rfl
    · simp only [coe_neg_sphere, map_neg]
      change (-(A v.val).toLinearMap).singularValues i = _
      rw [singularValues_neg])

theorem continuous_projectiveSingularValue (i : ℕ) : Continuous (projectiveSingularValue A i) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((continuous_singularValue i).comp (A.continuous.comp continuous_subtype_val))

/-- The actual projective singular-value gaps of a homogeneous continuous
linear pencil admit subordinate compact closed pieces under the corank
hypothesis in the paper's contradiction argument. -/
theorem projectiveGapCover [FiniteDimensional ℝ V] {n c : ℕ} (hcn : c ≤ n)
    (hE : finrank ℝ E = n)
    (hcor : ∀ u : sphere (0 : V) 1, n - finrank ℝ (A u.val).toLinearMap.range < c) :
    ∃ Y : Fin c → Set (ProjectiveTestPlane V), (⋃ i, Y i = univ) ∧
      (∀ i, IsClosed (Y i) ∧ IsCompact (Y i)) ∧
      ∀ i, Y i ⊆ {x | singularGap n i (fun k => projectiveSingularValue A k x)} := by
  apply compactClosedSingularGapCover _ (continuous_projectiveSingularValue A)
  intro x
  induction x using Quotient.inductionOn with | _ u =>
  let j := n - finrank ℝ (A u.val).toLinearMap.range
  exact ⟨⟨j, hcor u⟩, singularGap_at_corank hcn hE _ (hcor u)⟩

#print axioms projectiveTestPlaneEquiv
#print axioms continuous_projectiveSingularValue
#print axioms projectiveGapCover

end CriticalEmbedding.SignedPencils.P02
