import CriticalEmbedding.SignedPencils.P02.ProjectiveGapClass
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Counting the copies of the complex tautological line in the pencil source

Taking output rows of an operator commutes with restriction to a projective
line. Tensoring this coordinate change with the complex scalars identifies
the full source projection with the direct sum of the line projections.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Module Metric FiniteProjectorBundle
open scoped TensorProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Type*} [TopologicalSpace B]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
/-- The complexification of the tautological line tensored with a fixed
real coefficient space, represented by line-supported operators. -/
def tautologicalCoefficientBundle (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (t : B → ProjectiveTestPlane V) (ht : Continuous t) :
    FiniteProjectorBundle B := by
  let project (x : B) := projectiveTensorProjector (1 : E →L[ℝ] E) (t x)
  let pair (x : B) : ProjectiveTestPlane V × (E →L[ℝ] E) := (t x,1)
  let transform (z : ProjectiveTestPlane V × (E →L[ℝ] E)) :=
    projectiveTensorProjector (V := V) (E := E) z.2 z.1
  have hpair : Continuous pair := ht.prodMk (continuous_const (y := (1 : E →L[ℝ] E)))
  have htransform : Continuous transform := continuous_projectiveTensorProjector (V := V) (E := E)
  have hproject : Continuous project := htransform.comp (f := pair) hpair
  exact complexImageBundle project hproject (fun x => by
    change projectiveTensorProjector (1 : E →L[ℝ] E) (t x) *
        projectiveTensorProjector (1 : E →L[ℝ] E) (t x) = _
    rw [← projectiveTensorProjector_mul,one_mul])

/-- The actual rank-one real sign line after scalar extension. -/
abbrev complexSignLineOver (t : B → ProjectiveTestPlane V) (ht : Continuous t) :
    FiniteProjectorBundle B := tautologicalCoefficientBundle ℝ t ht

/-- The fixed basis on the coefficient space takes rows of ambient maps
without choosing a representative of any projective parameter. -/
def realOutputRows {n : ℕ} (b : Basis (Fin n) ℝ E) :
    (V →L[ℝ] E) ≃ₗ[ℝ] (Fin n → (V →L[ℝ] ℝ)) where
  toFun f i := (b.coord i).toContinuousLinearMap.comp f
  invFun g := b.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi g)
  left_inv f := by
    apply ContinuousLinearMap.ext
    intro v
    exact b.equivFun.symm_apply_apply (f v)
  right_inv g := by
    funext i
    apply ContinuousLinearMap.ext
    intro v
    exact congrFun (b.equivFun.apply_symm_apply (fun j => g j v)) i
  map_add' f g := by
    funext i
    apply ContinuousLinearMap.ext
    intro v
    exact (b.coord i).map_add (f v) (g v)
  map_smul' a f := by
    funext i
    apply ContinuousLinearMap.ext
    intro v
    exact (b.coord i).map_smul a (f v)

/-- Scalar extension of the row decomposition. Tensor product commutes
with this finite product. -/
def complexOutputRows {n : ℕ} (b : Basis (Fin n) ℝ E) :
    ComplexCoordinates (V →L[ℝ] E) ≃ₗ[ℂ] (Fin n → ComplexCoordinates (V →L[ℝ] ℝ)) :=
  (complexCoordinatesEquiv _).symm.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) (realOutputRows (V := V) b)).trans
    ((TensorProduct.piRight ℝ ℂ ℂ (fun _ : Fin n => V →L[ℝ] ℝ)).trans
      (LinearEquiv.piCongrRight fun _ => complexCoordinatesEquiv (V →L[ℝ] ℝ))))

theorem complexOutputRows_tmul {n : ℕ} (b : Basis (Fin n) ℝ E) (z : ℂ)
    (f : V →L[ℝ] E) (i : Fin n) :
    complexOutputRows b (complexCoordinatesEquiv _ (z ⊗ₜ[ℝ] f)) i =
      complexCoordinatesEquiv _ (z ⊗ₜ[ℝ] realOutputRows b f i) := by
  change _ = complexCoordinatesEquiv (V →L[ℝ] ℝ) (z ⊗ₜ[ℝ] realOutputRows b f i)
  simp only [complexOutputRows,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul,LinearEquiv.refl_apply,TensorProduct.piRight_apply,
    TensorProduct.piRightHom_tmul,LinearEquiv.piCongrRight_apply] <;> rfl

private theorem rows_twist {n : ℕ} (b : Basis (Fin n) ℝ E) (x : ProjectiveTestPlane V)
    (f : V →L[ℝ] E) (i : Fin n) :
    realOutputRows b (projectiveTensorProjector 1 x f) i =
      projectiveTensorProjector 1 x (realOutputRows b f i) := by
  induction x using Quotient.inductionOn with | _ u =>
  apply ContinuousLinearMap.ext
  intro v
  change b.coord i (inner ℝ u.val v • f u.val) = inner ℝ u.val v • b.coord i (f u.val)
  exact (b.coord i).map_smul _ _

private theorem complexRows_twist {n : ℕ} (b : Basis (Fin n) ℝ E)
    (x : ProjectiveTestPlane V) (w : ComplexCoordinates (V →L[ℝ] E)) (i : Fin n) :
    complexOutputRows b (complexifyMap (projectiveTensorProjector (1 : E →L[ℝ] E) x).toLinearMap w) i =
      complexifyMap (projectiveTensorProjector (1 : ℝ →L[ℝ] ℝ) x).toLinearMap
        (complexOutputRows b w i) := by
  obtain ⟨q, rfl⟩ := (complexCoordinatesEquiv (V →L[ℝ] E)).surjective w
  induction q using TensorProduct.inductionOn with
  | tmul z f =>
    simp only [complexifyMap_apply, LinearMap.baseChange_tmul, complexOutputRows_tmul]
    exact congrArg (fun v : V →L[ℝ] ℝ => complexCoordinatesEquiv _ (z ⊗ₜ[ℝ] v)) (rows_twist b x f i)
  | add q r hq hr =>
    simp only [map_add, Pi.add_apply, hq, hr]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
/-- The entire twisted source is precisely one copy of the complex sign
line per coefficient, by an ambient continuous linear equivalence. -/
def tautologicalMultiplicityIso {n : ℕ} (hE : finrank ℝ E = n)
    (t : B → ProjectiveTestPlane V) (ht : Continuous t) :
    Iso (tautologicalCoefficientBundle E t ht) ((complexSignLineOver t ht).copies n) := by
  let b := Module.finBasisOfFinrankEq ℝ E hE
  apply Iso.ofAmbientEquiv (complexOutputRows (V := V) b).toContinuousLinearEquiv
  intro x w
  funext i
  change complexOutputRows (V := V) b
      (complexifyMap (projectiveTensorProjector (1 : E →L[ℝ] E) (t x)).toLinearMap w) i =
    complexifyMap (projectiveTensorProjector (1 : ℝ →L[ℝ] ℝ) (t x)).toLinearMap
      (complexOutputRows (V := V) b w i)
  exact complexRows_twist (V := V) (E := E) b (t x) w i

theorem tautologicalMultiplicity_class {n : ℕ} (hE : finrank ℝ E = n)
    (t : B → ProjectiveTestPlane V) (ht : Continuous t) :
    kClass (tautologicalCoefficientBundle E t ht) = n • kClass (complexSignLineOver t ht) := by
  rw [← kClass_copies]
  exact congrArg Algebra.GrothendieckAddGroup.of
    ((classOf_eq_iff _ _).mpr ⟨tautologicalMultiplicityIso hE t ht⟩)

/-- The fixed coordinate target has one trivial complex line for every
real output dimension. -/
theorem trivialCoordinates_class {n : ℕ} (hF : finrank ℝ F = n) :
    kClass (trivial (B := B) (ComplexCoordinates F)) = n • kClass (trivial (B := B) ℂ) := by
  subst n
  rw [← kClass_copies]
  exact congrArg Algebra.GrothendieckAddGroup.of
    ((classOf_eq_iff _ _).mpr ⟨Iso.ofAmbientEquiv (ContinuousLinearEquiv.refl ℂ _)
      (fun _ _ => rfl)⟩)

/-- The factor on the right of the positive-gap relation is exactly
the square size times the reduced tautological class with the sign
from the left-to-right convention in the paper. -/
theorem projectiveGap_difference_eq_nsmul {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (A : V →L[ℝ] (E →L[ℝ] F)) (k : Fin n) :
    let t : projectiveCut A k → ProjectiveTestPlane V := Subtype.val
    kClass (leftSmallBundle A hE hF k) - kClass (rightSmallBundle A hE k) =
      n • (kClass (trivial (B := projectiveCut A k) ℂ) -
        kClass (complexSignLineOver t continuous_subtype_val)) := by
  dsimp only
  have hright : kClass (rightTotalBundle A k) =
      n • kClass (complexSignLineOver (fun x : projectiveCut A k => x.val) continuous_subtype_val) :=
    tautologicalMultiplicity_class hE (fun x : projectiveCut A k => x.val) continuous_subtype_val
  rw [projectiveGap_differenceClass, trivialCoordinates_class hF, hright]
  exact (smul_sub n _ _).symm

#print axioms tautologicalMultiplicityIso
#print axioms projectiveGap_difference_eq_nsmul

end CriticalEmbedding.SignedPencils.P02
