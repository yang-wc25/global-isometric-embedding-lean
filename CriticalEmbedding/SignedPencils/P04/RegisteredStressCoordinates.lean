import CriticalEmbedding.Endpoint.CanonicalHeldRows
import CriticalEmbedding.Endpoint.SignedGroupAssembly
import CriticalEmbedding.SignedPencils.P04.ReferenceLeadingCubic

/-! # Physical stress coordinates of the registered material frame

The unordered entries used by the material election represent the actual
symmetric tensor on the registered primal frame. Its doubled off-diagonal
terms and single diagonal terms give the full polarized reading. Thus the
installed sheet and its held kernel use one source equivalence.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P04

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Endpoint CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Incidence CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
open CriticalEmbedding.SignedPencils.P03
open scoped Classical BigOperators

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Expand both ordered entries of an unordered stress in the actual
primal basis. Symmetric products use the quotient's original scaling. -/
private def registeredStressTensor (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    PencilStressCoordinates n →ₗ[ℝ] S :=
  j.symm.toLinearMap.comp (∑ i : Fin n, ∑ k : Fin n,
    (LinearMap.proj (stressCoordinateIndex n (Sym2.mk i k)) : PencilStressCoordinates n →ₗ[ℝ] ℝ).smulRight
      (symmetricSquareProduct (Eu n) (b i) (b k)))

private theorem registeredStressTensor_diagonal (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (t : PencilStressCoordinates n) (u : StrongDual ℝ (Eu n)) :
    materialStressForm j (registeredStressTensor b j t) u u = pencilStressReading (terminalCovectorBasis b) t u u := by
  change mixedStressCovector j u u (registeredStressTensor b j t) = _
  rw [← supported_square_eq_mixed_diagonal]
  calc
    _ = ∑ i, ∑ k, t (stressCoordinateIndex n (Sym2.mk i k)) * (u (b i) * u (b k)) := by
      simp only [registeredStressTensor,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
        map_sum,map_smul,supportedRankCovectorSquare_product,smul_eq_mul] <;> rfl
    _ = pencilStressReading (terminalCovectorBasis b) t u u := by
      change _ = ∑ i, ∑ k, materialStressEntries n t i k *
        ((terminalCovectorBasis b).equivFun u i * (terminalCovectorBasis b).equivFun u k)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [terminalCovectorBasis_apply, terminalCovectorBasis_apply]
      rfl

private theorem registeredStressTensor_form (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (t : PencilStressCoordinates n) :
    materialStressForm j (registeredStressTensor b j t) = pencilStressReading (terminalCovectorBasis b) t := by
  let A := materialStressForm j (registeredStressTensor b j t)
  let B := pencilStressReading (terminalCovectorBasis b) t
  have diag (u) : A u u = B u u := registeredStressTensor_diagonal b j t u
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have h := diag (u+v)
  have sa : A v u = A u v := contractionKernelCovectorEval_symmetric _ v u
  have sb : B v u = B u v := materialStress_symm t _ _
  simp only [map_add,LinearMap.add_apply,sa,sb,diag u,diag v] at h
  change A u v = B u v
  linarith

private theorem registeredStressTensor_bijective (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    Function.Bijective (registeredStressTensor b j) := by
  let d := terminalCovectorBasis b
  constructor
  · intro s t h
    apply pencilStressReading_injective d
    exact (registeredStressTensor_form b j s).symm.trans
      ((congrArg (materialStressForm j) h).trans (registeredStressTensor_form b j t))
  · intro q
    let A := materialStressForm j q
    let entries : Matrix (Fin n) (Fin n) ℝ := fun i k => A (d i) (d k)
    have symm : entries.IsSymm := by
      ext i k
      exact contractionKernelCovectorEval_symmetric _ (d k) (d i)
    obtain ⟨t,ht⟩ := materialStress_represents entries symm
    have basisRead (i : Fin n) : d.equivFun (d i) = Pi.single i 1 := by
      ext k
      simp [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
    have eqn : pencilStressReading d t = A := by
      apply d.ext
      intro i
      apply d.ext
      intro k
      rw [pencilStressReading_apply,ht,basisRead,basisRead,coordinateStress_apply]
      simp [Pi.single_apply, entries]
    let x := registeredStressTensor b j t - q
    have zero (u : StrongDual ℝ (Eu n)) : materialStressForm j x u u = 0 := by
      change groupTensorReading j u u (registeredStressTensor b j t - q) = 0
      rw [map_sub,sub_eq_zero]
      exact congrArg (fun B : LinearMap.BilinForm ℝ (StrongDual ℝ (Eu n)) => B u u)
        ((registeredStressTensor_form b j t).trans eqn)
    refine ⟨t,sub_eq_zero.mp ?_⟩
    change x = 0
    by_contra hx
    let C : S →L[ℝ] ℝ := 0
    let τ : C.ker := ⟨x, by simp [C]⟩
    have htau : τ ≠ 0 := fun h => hx (congrArg Subtype.val h)
    apply physicalStressQuadratic_ne_zero j C htau
    apply DFunLike.ext
    intro u
    exact zero u

/-- The source identification used by the registered primal material
chart, with its original unordered coordinates. -/
def registeredStressCoordinates (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    S ≃ₗ[ℝ] PencilStressCoordinates n :=
  (LinearEquiv.ofBijective (registeredStressTensor b j) (registeredStressTensor_bijective b j)).symm

theorem registeredStressCoordinates_mixed (b : Basis (Fin n) ℝ (Eu n)) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (t : PencilStressCoordinates n) (u v : StrongDual ℝ (Eu n)) :
    u (contractionKernelCovectorEval (j ((registeredStressCoordinates b j).symm t)) v) =
      pencilStressReading (terminalCovectorBasis b) t u v :=
  congrArg (fun B : LinearMap.BilinForm ℝ (StrongDual ℝ (Eu n)) => B u v) (registeredStressTensor_form b j t)

variable {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Only the two actual finite output coordinate tests are needed to
build the installed pencil. The same tensor comparison then holds on
the larger kernel of the held rows. -/
theorem exists_registered_installed_pencil_rows (b : Basis (Fin n) ℝ (Eu n))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (C : S →L[ℝ] F)
    (B : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (R : PencilStressCoordinates n →ₗ[ℝ] Y)
    (target : F ≃ₗ[ℝ] ((Fin (verticalSlotCount n) → ℝ) × Y))
    (stack : ∀ i, target (C ((registeredStressCoordinates b j).symm (Pi.single i 1))) =
      (B (Pi.single i 1), R (Pi.single i 1))) :
    ∃ a : InstalledPencilRows j C (terminalCovectorBasis b) B R,
      a.source = registeredStressCoordinates b j ∧ a.target = target ∧ a.heldTensorEntries := by
  let d := terminalCovectorBasis b
  let a : InstalledPencilRows j C d B R := InstalledPencilRows.ofTensorBasis
    (registeredStressCoordinates b j) target stack (fun h i k => registeredStressCoordinates_mixed b j _ (d i) (d k))
  refine ⟨a,rfl,rfl,a.heldTensorEntries_of_basis ?_⟩
  intro h i k
  exact registeredStressCoordinates_mixed b j _ (d i) (d k)

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registeredStressCoordinates_mixed
#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_installed_pencil_rows
