import CriticalEmbedding.Coefficients.NormalMatrixCharacter
import CriticalEmbedding.Coefficients.NativeOrientationComparison

/-!
# Normal orientation coefficients as original singular homology classes

In each normal frame a relative class has an integral reading. Changing
the frame multiplies the reading by the sign of the change-of-basis
determinant, as follows from the actual matrix action on the original
pairs. The family of all these readings is the determinant orientation
lattice. This identifies the orientation lattice of a simple marked
root with the local singular homology group of its actual parameter
normal and commutes with transverse slice inclusion.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalOrientationClass

open CategoryTheory CategoryTheory.Limits Module Set Function
open LocalRelativeHomology SingularChainComparison NormalProductSuspension
open IncidenceOrientation NormalMatrixCharacter
open scoped Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

abbrev Frame (E : Type) [AddCommGroup E] [Module ℝ E] (n : ℕ) := Basis (Fin (n+1)) ℝ E

def coordinates (a : Frame E n) : E ≃L[ℝ] Vec n := a.equivFun.toContinuousLinearEquiv

theorem change_det (a b : Frame E n) : (b.toMatrix a).det≠0 := by
  have h := (b.isUnit_det a).ne_zero
  rwa [Basis.det_apply] at h

theorem change_coordinates (a b : Frame E n) :
    (coordinates a).trans (matrixAction (b.toMatrix a) (change_det a b))=coordinates b := by
  apply ContinuousLinearEquiv.ext
  funext x
  change (b.toMatrix a).mulVec (a.repr x)=b.repr x
  exact Basis.toMatrix_mulVec_repr a b x

theorem sign_reverse (a b : Frame E n) : basisSign b a=basisSign a b := by
  have h := basisSign_comp a b a
  rw [basisSign_self] at h
  calc
    basisSign b a=1*basisSign b a := (one_mul _).symm
    _=(basisSign a b*basisSign a b)*basisSign b a := by rw [basisSign_square]
    _=basisSign a b := by rw [mul_assoc,h,mul_one]

/-- Integral coordinates of a fixed actual normal class satisfy the
determinant transition law on every pair of bases, including a reversal. -/
theorem reading_transition (a b : Frame E n) (x : (integral (n+1)).obj (normalPair E)) :
    (basisGenerator E n b).hom x=basisSign a b*(basisGenerator E n a).hom x := by
  let H := integral (n+1)
  let A := matrixAction (b.toMatrix a) (change_det a b)
  have coords : H.map (normalLinear (coordinates a)) ≫ H.map (normalLinear A)=
      H.map (normalLinear (coordinates b)) := by
    rw [← H.map_comp,normalLinear_comp,change_coordinates]
  let y := H.map (normalLinear (coordinates a)) x
  have hy : H.map (normalLinear A) y=H.map (normalLinear (coordinates b)) x :=
    congrArg (fun g : H.obj (normalPair E) ⟶ H.obj (normalPair (Vec n)) => g x) coords
  change (coordinateGenerator n).hom (H.map (normalLinear (coordinates b)) x)=basisSign a b*(coordinateGenerator n).hom y
  have hs : sign (b.toMatrix a).det = basisSign b a := by
    let matrixSign (dec : DecidableEq (Fin (n+1))) : ℤ := by
      letI : DecidableEq (Fin (n+1)) := dec
      exact sign (b.toMatrix a).det
    exact congrArg matrixSign (Subsingleton.elim
      (inferInstance : DecidableEq (Fin (n+1)))
      (fun i j => Classical.propDecidable (i = j)))
  calc
    _=(coordinateGenerator n).hom (H.map (normalLinear A) y) := congrArg (coordinateGenerator n).hom hy.symm
    _=sign (b.toMatrix a).det*(coordinateGenerator n).hom y := matrix_action_sign _ (change_det a b) y
    _=basisSign a b*(coordinateGenerator n).hom y := by rw [hs,sign_reverse a b]

/-- The same class read in every basis. -/
def classMap (n : ℕ) : (integral (n+1)).obj (normalPair E) →+ OrientationLattice (Fin (n+1)) E where
  toFun x := ⟨fun a => (basisGenerator E n a).hom x,fun a b => reading_transition a b x⟩
  map_zero' := by apply Subtype.ext; funext a; exact map_zero (basisGenerator E n a).hom.hom
  map_add' x y := by apply Subtype.ext; funext a; exact map_add (basisGenerator E n a).hom.hom x y

theorem classMap_bijective (a : Frame E n) : Bijective (classMap (E := E) n) := by
  let e := basisGenerator E n a
  constructor
  · intro x y eq
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    exact congrArg (fun z : OrientationLattice (Fin (n+1)) E => z.val a) eq
  · intro z
    let x := e.inv (z.val a)
    have hx : e.hom x=z.val a := congrArg (fun g : IntObject ⟶ IntObject => g (z.val a)) e.inv_hom_id
    refine ⟨x,Subtype.ext ?_⟩
    funext b
    change (basisGenerator E n b).hom x=z.val b
    rw [reading_transition a b]
    exact (congrArg (fun v : ℤ => basisSign a b*v) hx).trans (z.property a b).symm

/-- Pointwise equivalence of the original relative group with the
integral normal orientation lattice. The chosen basis proves
bijectivity; the underlying morphism reads every basis at once. -/
def classIso (a : Frame E n) : (integral (n+1)).obj (normalPair E) ≃+ OrientationLattice (Fin (n+1)) E :=
  AddEquiv.ofBijective (classMap n) (classMap_bijective a)

theorem classIso_independent (a b : Frame E n) : classIso a=classIso b := by
  apply AddEquiv.ext
  intro x
  rfl

theorem coordinate_pull (A : E ≃L[ℝ] F) (b : Frame F n) :
    A.trans (coordinates b)=coordinates (b.map A.toLinearEquiv.symm) := by
  apply ContinuousLinearEquiv.ext
  funext x
  funext j
  change b.repr (A x) j=(b.map A.toLinearEquiv.symm).repr x j
  rfl

/-- The orientation action of an original linear isomorphism is covariant:
the class in a target basis is read in the pulled-back basis. -/
theorem class_natural (A : E ≃L[ℝ] F) (x : (integral (n+1)).obj (normalPair E)) :
    classMap n ((integral (n+1)).map (normalLinear A) x)=transport A.toLinearEquiv (classMap n x) := by
  apply Subtype.ext
  funext b
  let H := integral (n+1)
  have eq : H.map (normalLinear A) ≫ H.map (normalLinear (coordinates b))=
      H.map (normalLinear (coordinates (b.map A.toLinearEquiv.symm))) := by
    rw [← H.map_comp,normalLinear_comp,coordinate_pull]
  change (coordinateGenerator n).hom (H.map (normalLinear (coordinates b)) (H.map (normalLinear A) x))=
    (coordinateGenerator n).hom (H.map (normalLinear (coordinates (b.map A.toLinearEquiv.symm))) x)
  apply congrArg (coordinateGenerator n).hom
  exact congrArg (fun g : H.obj (normalPair E) ⟶ H.obj (normalPair (Vec n)) => g x) eq

/-- The same equivalence with an arbitrary positive numerical rank. -/
def positiveClassIso {c : ℕ} (pos : 0<c) (a : Basis (Fin c) ℝ E) :
    (integral c).obj (normalPair E) ≃+ OrientationLattice (Fin c) E := by
  cases c with
  | zero => omega
  | succ n => exact classIso a

theorem positive_natural {c : ℕ} (pos : 0<c) (a : Basis (Fin c) ℝ E) (b : Basis (Fin c) ℝ F)
    (A : E ≃L[ℝ] F) (x : (integral c).obj (normalPair E)) :
    positiveClassIso pos b ((integral c).map (normalLinear A) x)=
      transport A.toLinearEquiv (positiveClassIso pos a x) := by
  cases c with
  | zero => omega
  | succ n => exact class_natural A x

def underlyingGroup {X Y : IntMod} (e : X ≅ Y) : X ≃+ Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := congrArg (fun m : X ⟶ X => m x) e.hom_inv_id
  right_inv y := congrArg (fun m : Y ⟶ Y => m y) e.inv_hom_id
  map_add' := e.hom.hom.map_add

/-- Homology of the actual closed disk with its center removed has the
same orientation lattice, independently of the positive radius. -/
def diskClassIso (a : Frame E n) (r : ℝ) (hr : 0 < r) :
    (integral (n+1)).obj (diskPair E r) ≃+ OrientationLattice (Fin (n+1)) E :=
  (underlyingGroup (diskInclusionIso E r hr IntObject (n+1))).trans (classIso a)

section Marked

variable {P S : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {U K T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup K] [Module ℝ K]
  [AddCommGroup T] [Module ℝ T] {ι : Type*} [Fintype ι]

local instance closedSubspace {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Z : Submodule ℝ W) : IsClosed (Z : Set W) := Z.closed_of_finiteDimensional

def parameterFrame {w c : ℕ} (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×T →ₗ[ℝ] (Fin w → ℝ))
    (onto : Surjective A) (q : Basis (Fin c) ℝ ((Fin w → ℝ) ⧸ B.range)) :
    Basis (Fin c) ℝ (P ⧸ IncidenceNormal.projectedTangent A B) :=
  q.map (IncidenceNormal.normalEquiv A B onto).symm

/-- The marked determinant coefficient is the top integral homology of
the true parameter-normal pair. The mark and equation derivatives may
have unrelated domains and the left lift may have either sign. -/
def markedIso {w c : ℕ} (L : Submodule ℝ T) (l : T) (nz : l≠0) (span : L=Submodule.span ℝ {l})
    (b : Basis (Fin w) ℝ K) (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×T →ₗ[ℝ] (Fin w → ℝ))
    (onto : Surjective A) (simple : B.ker=Submodule.span ℝ {((0:U),l)})
    (z : Basis ι ℝ (U × (L →ₗ[ℝ] (T ⧸ L)))) (q : Basis (Fin c) ℝ ((Fin w → ℝ) ⧸ B.range)) (pos : 0<c) :
    RelativeLattice ι (Fin c) (U × (L →ₗ[ℝ] (T ⧸ L))) (L →ₗ[ℝ] Module.Dual ℝ K) ≃+
      (integral c).obj (normalPair (P ⧸ IncidenceNormal.projectedTangent A B)) :=
  (simpleRootCoefficient L l nz span b A B onto simple z q).trans
    (positiveClassIso pos (parameterFrame A B onto q)).symm

theorem marked_read {w c : ℕ} (L : Submodule ℝ T) (l : T) (nz : l≠0) (span : L=Submodule.span ℝ {l})
    (b : Basis (Fin w) ℝ K) (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×T →ₗ[ℝ] (Fin w → ℝ))
    (onto : Surjective A) (simple : B.ker=Submodule.span ℝ {((0:U),l)})
    (z : Basis ι ℝ (U × (L →ₗ[ℝ] (T ⧸ L)))) (q : Basis (Fin c) ℝ ((Fin w → ℝ) ⧸ B.range))
    (pos : 0<c) (v : RelativeLattice ι (Fin c) (U × (L →ₗ[ℝ] (T ⧸ L))) (L →ₗ[ℝ] Module.Dual ℝ K)) :
    positiveClassIso pos (parameterFrame A B onto q) (markedIso L l nz span b A B onto simple z q pos v)=
      simpleRootCoefficient L l nz span b A B onto simple z q v :=
  AddEquiv.apply_symm_apply _ _

/-- On a transverse slice the actual induced singular homology map
sends the class of each mark coefficient to its ambient class. -/
theorem marked_slice {w c : ℕ} (L : Submodule ℝ T) (l : T) (nz : l≠0) (span : L=Submodule.span ℝ {l})
    (b : Basis (Fin w) ℝ K) (A : P →ₗ[ℝ] (Fin w → ℝ)) (B : U×T →ₗ[ℝ] (Fin w → ℝ)) (i : S →ₗ[ℝ] P)
    (onto : Surjective A) (small : Surjective (A.comp i)) (simple : B.ker=Submodule.span ℝ {((0:U),l)})
    (z : Basis ι ℝ (U × (L →ₗ[ℝ] (T ⧸ L)))) (q : Basis (Fin c) ℝ ((Fin w → ℝ) ⧸ B.range))
    (pos : 0<c) (v : RelativeLattice ι (Fin c) (U × (L →ₗ[ℝ] (T ⧸ L))) (L →ₗ[ℝ] Module.Dual ℝ K)) :
    (integral c).map (normalLinear (sliceEquiv A B i onto small).toContinuousLinearEquiv)
      (markedIso L l nz span b (A.comp i) B small simple z q pos v)=markedIso L l nz span b A B onto simple z q pos v := by
  apply (positiveClassIso pos (parameterFrame A B onto q)).injective
  rw [positive_natural pos (parameterFrame (A.comp i) B small q),marked_read,marked_read]
  exact small_large_simpleRootCoefficient L l nz span b A B i onto small simple z q v

end Marked

#print axioms reading_transition
#print axioms class_natural
#print axioms positiveClassIso
#print axioms markedIso
#print axioms marked_slice

end CriticalEmbedding.Coefficients.NormalOrientationClass
