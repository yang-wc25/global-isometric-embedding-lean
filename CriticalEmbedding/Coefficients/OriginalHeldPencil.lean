import CriticalEmbedding.Coefficients.NativeGammaKernel
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The original held stress as a pencil of bilinear forms

The direction space is the actual cotangent fiber. The bilinear form is
the associated form of the original quotient stress reading, so its
diagonal is exactly that reading. The whole kernel, its dimension,
signature bounds, optional square readings and any later compression
are transported through one explicit linear equivalence.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Set Function Manifold QuadraticMap GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients

namespace HeldPencil

section Algebra

variable {V X Y Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

/-- Polarization is normalized so that the diagonal retains the
original quadratic value, including its original metric convention. -/
def bilinear (σ : V →ₗ[ℝ] QuadraticForm ℝ X) : V →ₗ[ℝ] LinearMap.BilinForm ℝ X :=
  (QuadraticMap.associatedHom ℝ).comp σ

theorem bilinear_diagonal (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (v : V) (x : X) :
    bilinear σ v x x = σ v x :=
  QuadraticMap.associated_eq_self_apply ℝ (σ v) x

theorem bilinear_symm (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (v : V) (x y : X) :
    bilinear σ v x y = bilinear σ v y x :=
  QuadraticMap.associated_isSymm ℝ (σ v) x y

theorem bilinear_quadratic (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (v : V) :
    (bilinear σ v).toQuadraticMap = σ v :=
  QuadraticMap.toQuadraticMap_associated ℝ (σ v)

theorem bilinear_injective (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) :
    Injective (bilinear σ) := by
  intro u v huv
  apply hσ
  apply QuadraticMap.ext
  intro x
  exact (bilinear_diagonal σ u x).symm.trans
    ((congrArg (fun B : LinearMap.BilinForm ℝ X => B x x) huv).trans (bilinear_diagonal σ v x))

def space (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (L : V →ₗ[ℝ] Y) :
    Submodule ℝ (LinearMap.BilinForm ℝ X) := ((bilinear σ).comp L.ker.subtype).range

/-- No coefficient vector is lost by passing from the original held
kernel to its actual bilinear forms. -/
def equiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y) :
    L.ker ≃ₗ[ℝ] space σ L :=
  LinearEquiv.ofInjective ((bilinear σ).comp L.ker.subtype)
    ((bilinear_injective σ hσ).comp Subtype.val_injective)

@[simp] theorem equiv_val (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (v : L.ker) : (equiv σ hσ L v : LinearMap.BilinForm ℝ X) = bilinear σ v := rfl

theorem equiv_diagonal (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (v : L.ker) (x : X) : (equiv σ hσ L v).val x x = σ v.val x :=
  (congrArg (fun B : LinearMap.BilinForm ℝ X => B x x) (equiv_val σ hσ L v)).trans
    (bilinear_diagonal σ v.val x)

theorem space_finrank (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y) :
    Module.finrank ℝ (space σ L) = Module.finrank ℝ L.ker := (equiv σ hσ L).finrank_eq.symm

theorem space_symm (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (L : V →ₗ[ℝ] Y)
    (Q : space σ L) (x y : X) : Q.val x y = Q.val y x := by
  obtain ⟨v,hv⟩ := Q.property
  rw [← hv]
  exact bilinear_symm σ v x y

/-- An optional row is the original diagonal reading on the pencil. -/
def square (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (L : V →ₗ[ℝ] Y) (x : X) :
    space σ L →ₗ[ℝ] ℝ where
  toFun Q := (Q : LinearMap.BilinForm ℝ X) x x
  map_add' Q R := rfl
  map_smul' c Q := rfl

theorem square_equiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (x : X) (v : L.ker) : square σ L x (equiv σ hσ L v) = σ v x := bilinear_diagonal σ v x

theorem masked_square_equiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (x : X) (mask : ℝ) (v : L.ker) :
    (mask • square σ L x) (equiv σ hσ L v) = mask * σ v x := by
  simp only [LinearMap.smul_apply,smul_eq_mul,square_equiv]

/-- Any compression is carried to the complete original held pencil
through the same equivalence, including its full kernel. -/
def residual (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) : space σ L →ₗ[ℝ] Z := C.comp (equiv σ hσ L).symm.toLinearMap

theorem residual_equiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) (v : L.ker) : residual σ hσ L C (equiv σ hσ L v) = C v := by
  change C ((equiv σ hσ L).symm (equiv σ hσ L v)) = C v
  rw [LinearEquiv.symm_apply_apply]

theorem residual_surjective (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) (hC : Surjective C) : Surjective (residual σ hσ L C) := by
  intro z
  obtain ⟨v,hv⟩ := hC z
  exact ⟨equiv σ hσ L v,(residual_equiv σ hσ L C v).trans hv⟩

/-- Transport between the kernels of two specified row maps. Both maps
remain explicit when their domains are themselves subspaces. -/
private def kernelOfIntertwiner {A B T : Type*}
    [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    [AddCommMonoid T] [Module ℝ T]
    (e : A ≃ₗ[ℝ] B) (f : A →ₗ[ℝ] T) (g : B →ₗ[ℝ] T)
    (agree : ∀ v, g (e v) = f v) : f.ker ≃ₗ[ℝ] g.ker where
  toFun v := ⟨e v.val, (agree v.val).trans v.property⟩
  invFun v := ⟨e.symm v.val, by
    change f (e.symm v.val) = 0
    rw [←agree,e.apply_symm_apply]
    exact v.property⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_add' v w := Subtype.ext (e.map_add v.val w.val)
  map_smul' c v := Subtype.ext (e.map_smul c v.val)

def residualKernelEquiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) : C.ker ≃ₗ[ℝ] (residual σ hσ L C).ker :=
  kernelOfIntertwiner (A := ↥L.ker) (B := ↥(space σ L)) (T := Z)
    (equiv σ hσ L) C (residual σ hσ L C) (residual_equiv σ hσ L C)

theorem residualKernel_form (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) (v : C.ker) :
    ((residualKernelEquiv σ hσ L C v).val : LinearMap.BilinForm ℝ X) = bilinear σ v.val.val := rfl

theorem residualKernel_finrank (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) :
    Module.finrank ℝ (residual σ hσ L C).ker = Module.finrank ℝ C.ker :=
  (residualKernelEquiv σ hσ L C).finrank_eq.symm

theorem residualKernel_square (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (C : L.ker →ₗ[ℝ] Z) (v : C.ker) (x : X) :
    ((residualKernelEquiv σ hσ L C v).val : LinearMap.BilinForm ℝ X) x x = σ v.val.val x :=
  bilinear_diagonal σ v.val.val x

/-- Restriction of the actual bilinear forms to a prescribed set of
first arguments. Taking its kernel expresses one or several direction
conditions without replacing the underlying held pencil. -/
def directions (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (U : Set X) :
    W →ₗ[ℝ] (U → X → ℝ) where
  toFun Q u x := Q.val u.val x
  map_add' Q R := rfl
  map_smul' c Q := rfl

theorem mem_directions_ker (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (U : Set X) (Q : W) :
    Q ∈ (directions W U).ker ↔ ∀ u ∈ U, ∀ x : X, Q.val u x = 0 := by
  constructor
  · intro h u hu x
    exact congrFun (congrFun h ⟨u,hu⟩) x
  · intro h
    exact funext fun u => funext fun x => h u.val u.property x

/-- The original tensor's direction equations use the same normalized
polarization as the full pencil. -/
def tensorDirections (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (L : V →ₗ[ℝ] Y) (U : Set X) :
    L.ker →ₗ[ℝ] (U → X → ℝ) where
  toFun v u x := bilinear σ (v : V) u.val x
  map_add' v w := by
    funext u x
    exact congrArg (fun B : LinearMap.BilinForm ℝ X => B u.val x) (map_add (bilinear σ) v.val w.val)
  map_smul' c v := by
    funext u x
    exact congrArg (fun B : LinearMap.BilinForm ℝ X => B u.val x) (map_smul (bilinear σ) c v.val)

theorem tensorDirections_eq (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ)
    (L : V →ₗ[ℝ] Y) (U : Set X) :
    tensorDirections σ L U = (directions (space σ L) U).comp (equiv σ hσ L).toLinearMap := rfl

def directionsEquiv (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ)
    (L : V →ₗ[ℝ] Y) (U : Set X) :
    (tensorDirections σ L U).ker ≃ₗ[ℝ] (directions (space σ L) U).ker :=
  kernelOfIntertwiner (A := ↥L.ker) (B := ↥(space σ L)) (T := ↥U → X → ℝ)
    (equiv σ hσ L) (tensorDirections σ L U) (directions (space σ L) U) (fun _ => rfl)

theorem directionsEquiv_form (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ)
    (L : V →ₗ[ℝ] Y) (U : Set X) (v : (tensorDirections σ L U).ker) :
    ((directionsEquiv σ hσ L U v).val : LinearMap.BilinForm ℝ X) = bilinear σ v.val.val := rfl

theorem directions_finrank (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ)
    (L : V →ₗ[ℝ] Y) (U : Set X) :
    Module.finrank ℝ (directions (space σ L) U).ker = Module.finrank ℝ (tensorDirections σ L U).ker :=
  (directionsEquiv σ hσ L U).finrank_eq.symm

/-- A later compression and any number of direction equations are
simultaneously retained on the original tensor, rather than tested on
independently chosen representatives. -/
theorem residual_directions (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ)
    (L : V →ₗ[ℝ] Y) (C : L.ker →ₗ[ℝ] Z) (U : Set X) (v : C.ker) :
    (residualKernelEquiv σ hσ L C v).val ∈ (directions (space σ L) U).ker ↔
      ∀ u ∈ U, ∀ x : X, bilinear σ v.val.val u x = 0 := by
  rw [mem_directions_ker]
  rfl

end Algebra

section Inertia

variable {V X Y : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
  [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The two real indices apply to every nonzero form in the actual
held image, with no separately chosen stress representative. -/
theorem space_inertia (σ : V →ₗ[ℝ] QuadraticForm ℝ X) (hσ : Injective σ) (L : V →ₗ[ℝ] Y)
    (k : ℕ) (hin : ∀ v : V, v ≠ 0 → L v = 0 → k ≤ sigPos (σ v) ∧ k ≤ sigNeg (σ v)) :
    ∀ Q : space σ L, Q ≠ 0 → k ≤ sigPos (Q.val.toQuadraticMap) ∧ k ≤ sigNeg (Q.val.toQuadraticMap) := by
  intro Q hQ
  let v := (equiv σ hσ L).symm Q
  have hv : v ≠ 0 := fun h => hQ ((equiv σ hσ L).symm.map_eq_zero_iff.mp h)
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  have he : Q.val.toQuadraticMap = σ (v : V) := by
    have hh := congrArg Subtype.val ((equiv σ hσ L).apply_symm_apply Q)
    change bilinear σ (v : V) = Q.val at hh
    rw [← hh,bilinear_quadratic]
  rw [he]
  exact hin v hv' v.property

end Inertia

end HeldPencil

namespace NativeStress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {q : ℕ}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Cot" x => (TangentSpace I x →L[ℝ] ℝ)

/-- The pencil's direction dimension is the manifold's actual tangent
dimension, including the zero-dimensional algebraic case. -/
theorem originalCotangent_finrank {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (x : M) :
    Module.finrank ℝ (Cot x) = n := by
  calc
    _ = Module.finrank ℝ (TangentSpace I x →ₗ[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap : (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cot x).finrank_eq.symm
    _ = Module.finrank ℝ (TangentSpace I x) := Subspace.dual_finrank_eq
    _ = n := by
      change Module.finrank ℝ E = n
      simpa using b.equivFun.finrank_eq

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

/-- The direction space of the original physical stress is the actual
cotangent fiber, without choosing a new Euclidean stress model. -/
def originalHeldForms (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) :
    Submodule ℝ (LinearMap.BilinForm ℝ (Cot x)) :=
  HeldPencil.space (Stress.referenceNormalSprayStressQuadratic I M x) L

def originalHeldFormsEquiv (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) :
    L.ker ≃ₗ[ℝ] originalHeldForms x L :=
  HeldPencil.equiv (Stress.referenceNormalSprayStressQuadratic I M x)
    (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).1 L

theorem originalHeldForms_diagonal (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (v : L.ker) (ξ : Cot x) :
    (originalHeldFormsEquiv x L v : LinearMap.BilinForm ℝ (Cot x)) ξ ξ = originalSquare (I := I) x ξ v :=
  HeldPencil.equiv_diagonal (Stress.referenceNormalSprayStressQuadratic I M x)
    (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).1 L v ξ

theorem originalHeldForms_symm (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ))
    (Q : originalHeldForms x L) (ξ η : Cot x) : Q.val ξ η = Q.val η ξ :=
  HeldPencil.space_symm _ _ Q ξ η

theorem originalHeldForms_finrank (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) :
    Module.finrank ℝ (originalHeldForms x L) = Module.finrank ℝ L.ker :=
  (originalHeldFormsEquiv x L).finrank_eq.symm

theorem originalHeldForms_inertia (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (k : ℕ)
    (hin : ∀ v : Old x, v ≠ 0 → L v = 0 →
      k ≤ sigPos (Stress.referenceNormalSprayStressQuadratic I M x v) ∧
      k ≤ sigNeg (Stress.referenceNormalSprayStressQuadratic I M x v)) :
    ∀ Q : originalHeldForms x L, Q ≠ 0 →
      k ≤ sigPos Q.val.toQuadraticMap ∧ k ≤ sigNeg Q.val.toQuadraticMap :=
  HeldPencil.space_inertia _ (Stress.referenceNormalSprayStressQuadratic_spec (I := I) (M := M) x).1 L k hin

/-- The metric floor is expressed with the original tensor representative;
no norm on the bilinear-form image is substituted for the prescribed one. -/
theorem originalHeldForms_floor {J : Type*} [Fintype J]
    (x : M) (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (row : J → Cot x) (mask : J → ℝ)
    (s : Finset J) (κ : ℝ) (measure : Old x → ℝ)
    (floor : ∀ v : Old x, L v = 0 → κ*measure v ≤ ∑ i ∈ s, (mask i * originalSquare (I := I) x (row i) v)^2) :
    ∀ Q : originalHeldForms x L,
      κ*measure ((originalHeldFormsEquiv x L).symm Q) ≤ ∑ i ∈ s, (mask i * Q.val (row i) (row i))^2 := by
  intro Q
  let v := (originalHeldFormsEquiv x L).symm Q
  have hread (i : J) : Q.val (row i) (row i) = originalSquare (I := I) x (row i) v := by
    have h := originalHeldForms_diagonal x L v (row i)
    rwa [show originalHeldFormsEquiv x L v = Q from (originalHeldFormsEquiv x L).apply_symm_apply Q] at h
  simpa only [hread] using floor v v.property

section Native

open FlagStarRows Incidence Incidence.OldRows Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable [CompactSpace M] {n : ℕ} {pos : 0<n} (D : NativeInventory I M n pos)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The operator defining the pencil is the same actual restored,
coupled, pulse-weighted physical held operator. -/
def nativeOriginalHeldOperator {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (mark : PaidMark n M lo hi) : Old mark.1 →ₗ[ℝ] (Fin (D.beforePulse+1) → ℝ) :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let det := restoredMasterCode z D.name recv (rowCode code)
  let A := CoupledQuint.measuring pos D.name
    (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  let pub := publicScalar axis z raw
  let diag := paidPulse (Fin.last D.beforePulse) (lo := lo) (hi := hi) (M := M)
  (originalHeld foot A ds d base recv diag δ C det (originalPublicHarmonic (I := I) foot angles pub) (ε,mark)).toLinearMap

/-- The exact native kernel supplies the full dimension required by the
signed-pencil arguments on the original cotangent direction space. -/
theorem native_original_pencil_dimension {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) {lo hi : ℝ} (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) (mark : PaidMark n M lo hi)
    (h : NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark) :
    Module.finrank ℝ (originalHeldForms mark.1
      (nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) = 2*n-1 := by
  rw [originalHeldForms_finrank]
  exact h.1.2.1

end Native

end NativeStress

#print axioms HeldPencil.space_inertia
#print axioms HeldPencil.directions_finrank
#print axioms NativeStress.originalCotangent_finrank
#print axioms NativeStress.originalHeldForms_floor
#print axioms NativeStress.native_original_pencil_dimension

end CriticalEmbedding.Coefficients
