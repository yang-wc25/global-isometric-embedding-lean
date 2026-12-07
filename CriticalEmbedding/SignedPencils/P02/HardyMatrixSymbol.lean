import CriticalEmbedding.SignedPencils.P02.HardySymbolCalculus
import CriticalEmbedding.SignedPencils.P02.FredholmParametrix
import CriticalEmbedding.SignedPencils.P02.StableSignSymbol
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix-valued Hardy symbols and their actual Fredholm parametrices

The finite amplification is the Hilbert direct sum of copies of the same
Hardy space. Matrix entries act by the genuine scalar Toeplitz operators.
Finite sums of compact scalar defects give the matrix defect. Consequently
the pointwise inverse of the actual stable sign symbol is a parametrix;
unitarity or a separate Fredholm hypothesis is not required.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Matrix MeasureTheory

universe u v

section Amplification

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ι : Type v} [Fintype ι] [DecidableEq ι]

abbrev HilbertCopies (H : Type u) (ι : Type v) := PiLp 2 (fun _ : ι => H)

def hilbertCopyInsert (i : ι) : H →L[ℂ] HilbertCopies H ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : ι => H) i)

@[simp] theorem hilbertCopyInsert_apply (i : ι) (x : H) (j : ι) :
    hilbertCopyInsert i x j = (Pi.single i x : ι → H) j := rfl

/-- Apply a matrix of actual bounded operators to the finite Hilbert sum. -/
def matrixAmplification (A : Matrix ι ι (H →L[ℂ] H)) :
    HilbertCopies H ι →L[ℂ] HilbertCopies H ι :=
  ∑ i, ∑ j, (hilbertCopyInsert i).comp
    ((A i j).comp (PiLp.proj 2 (fun _ : ι => H) j))

@[simp] theorem matrixAmplification_apply (A : Matrix ι ι (H →L[ℂ] H))
    (x : HilbertCopies H ι) (i : ι) :
    matrixAmplification A x i = ∑ j, A i j (x j) := by
  simp [matrixAmplification, Pi.single_apply, Finset.sum_ite_irrel, eq_comm]

theorem matrixAmplification_add (A B : Matrix ι ι (H →L[ℂ] H)) :
    matrixAmplification (A+B) = matrixAmplification A + matrixAmplification B := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).injective
  funext i
  change matrixAmplification (A+B) x i =
    matrixAmplification A x i + matrixAmplification B x i
  simp only [matrixAmplification_apply, Matrix.add_apply, ContinuousLinearMap.add_apply,
    Finset.sum_add_distrib]

theorem matrixAmplification_one :
    matrixAmplification (1 : Matrix ι ι (H →L[ℂ] H)) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).injective
  funext i
  change matrixAmplification (1 : Matrix ι ι (H →L[ℂ] H)) x i = x i
  rw [matrixAmplification_apply,Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Matrix.one_apply,hji.symm]
  · simp

theorem matrixAmplification_mul (A B : Matrix ι ι (H →L[ℂ] H)) :
    matrixAmplification (A*B) = matrixAmplification A * matrixAmplification B := by
  apply ContinuousLinearMap.ext
  intro x
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).injective
  funext i
  change matrixAmplification (A*B) x i = matrixAmplification A (matrixAmplification B x) i
  simp only [matrixAmplification_apply, Matrix.mul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply, map_sum]
  exact Finset.sum_comm

def matrixAmplificationHom : Matrix ι ι (H →L[ℂ] H) →+*
    (HilbertCopies H ι →L[ℂ] HilbertCopies H ι) where
  toFun := matrixAmplification
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).injective
    funext i
    change matrixAmplification (0 : Matrix ι ι (H →L[ℂ] H)) x i = 0
    simp
  map_one' := matrixAmplification_one
  map_add' := matrixAmplification_add
  map_mul' := matrixAmplification_mul

/-- Compactness of every entry gives compactness of the actual matrix
operator, including the zero-dimensional amplification. -/
theorem matrixAmplification_compact (A : Matrix ι ι (H →L[ℂ] H))
    (hA : ∀ i j, IsCompactOperator (A i j)) : IsCompactOperator (matrixAmplification A) := by
  change matrixAmplification A ∈ compactOperator (RingHom.id ℂ) _ _
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact ((hA i j).comp_clm (PiLp.proj 2 (fun _ : ι => H) j)).clm_comp (hilbertCopyInsert i)

/-- A finite matrix uses only the scalar additive calculus and its
compact product defect. The proof takes place in a fixed normed space
before specializing to the surface-measure Hardy space. -/
theorem matrixAmplification_symbol_defect {R : Type*} [Ring R]
    (T : R →+ (H →L[ℂ] H))
    (hT : ∀ a b, IsCompactOperator (T a * T b - T (a*b)))
    (A B : Matrix ι ι R) :
    IsCompactOperator
      (matrixAmplification (fun i j => T (A i j)) * matrixAmplification (fun i j => T (B i j)) -
        matrixAmplification (fun i j => T ((A*B) i j))) := by
  let P : Matrix ι ι (H →L[ℂ] H) := fun i j => T (A i j)
  let Q : Matrix ι ι (H →L[ℂ] H) := fun i j => T (B i j)
  let R₀ : Matrix ι ι (H →L[ℂ] H) := fun i j => T ((A*B) i j)
  have hD (i j : ι) : IsCompactOperator ((P*Q-R₀) i j) := by
    let defect (k : ι) : H →L[ℂ] H := T (A i k) * T (B k j) - T (A i k * B k j)
    have entry : (P*Q-R₀) i j = ∑ k, defect k := by
      change (∑ k, T (A i k) * T (B k j)) - T (∑ k, A i k * B k j) =
        ∑ k, (T (A i k) * T (B k j) - T (A i k * B k j))
      rw [map_sum]
      simp only [Finset.sum_sub_distrib]
    rw [entry]
    change (∑ k, defect k) ∈ compactOperator (RingHom.id ℂ) H H
    apply Submodule.sum_mem
    intro k _
    exact hT (A i k) (B k j)
  have he : matrixAmplification (P*Q-R₀) = matrixAmplification P * matrixAmplification Q - matrixAmplification R₀ :=
    (map_sub (matrixAmplificationHom (H := H) (ι := ι)) (P*Q) R₀).trans
      (congrArg (fun B' => B' - matrixAmplification R₀) (matrixAmplification_mul P Q))
  change IsCompactOperator (matrixAmplification P * matrixAmplification Q - matrixAmplification R₀)
  rw [← he]
  exact matrixAmplification_compact (P*Q-R₀) hD

end Amplification

section SphereMatrices

variable {m : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]

abbrev sphereToeplitzMap (m : ℕ) :=
  hardyToeplitz (hardySurfaceMeasure m) (sphereHolomorphicPolynomials m)

abbrev HardyVectorSpace (m : ℕ) (ι : Type v) := HilbertCopies (sphereHardySpace m) ι

def sphereMatrixToeplitz (A : Matrix ι ι C(HardySphere m, ℂ)) :
    HardyVectorSpace m ι →L[ℂ] HardyVectorSpace m ι :=
  matrixAmplification (fun i j => sphereToeplitzMap m (A i j))

@[simp] theorem sphereMatrixToeplitz_one :
    sphereMatrixToeplitz (1 : Matrix ι ι C(HardySphere m, ℂ)) = 1 := by
  have h : (fun i j => sphereToeplitzMap m ((1 : Matrix ι ι C(HardySphere m, ℂ)) i j)) =
      (1 : Matrix ι ι (sphereHardySpace m →L[ℂ] sphereHardySpace m)) := by
    funext i j
    by_cases hij : i = j
    · simp [Matrix.one_apply, hij, sphereToeplitzMap, hardyToeplitz_one]
    · simp [Matrix.one_apply, hij]
  change matrixAmplification _ = 1
  rw [h, matrixAmplification_one]

/-- The finite amplification of the scalar compact product defect. -/
theorem sphereMatrixToeplitz_mul_sub_compact (hm : 0 < m)
    (A B : Matrix ι ι C(HardySphere m, ℂ)) :
    IsCompactOperator (sphereMatrixToeplitz A * sphereMatrixToeplitz B -
      sphereMatrixToeplitz (A*B)) := by
  exact matrixAmplification_symbol_defect (sphereToeplitzMap m).toLinearMap.toAddMonoidHom
    (fun a b => sphereToeplitz_mul_sub_compact hm a b) A B

private theorem compact_sub_congr_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P Q R : H →L[ℂ] H) (h : Q=R) (hk : IsCompactOperator (P-Q)) : IsCompactOperator (P-R) :=
  h ▸ hk

private theorem sphereMatrixToeplitz_inverse_defect (hm : 0 < m)
    (A B : Matrix ι ι C(HardySphere m, ℂ)) (h : A*B=1) :
    IsCompactOperator (sphereMatrixToeplitz A * sphereMatrixToeplitz B -
      (1 : HardyVectorSpace m ι →L[ℂ] HardyVectorSpace m ι)) :=
  compact_sub_congr_right _ (sphereMatrixToeplitz (A*B)) 1
    ((congrArg (fun D : Matrix ι ι C(HardySphere m,ℂ) => sphereMatrixToeplitz D) h).trans
      sphereMatrixToeplitz_one) (sphereMatrixToeplitz_mul_sub_compact hm A B)

/-- A pointwise inverse continuous matrix symbol gives an actual Fredholm
operator on the finite Hilbert sum, using its inverse symbol as parametrix. -/
theorem sphereMatrixToeplitz_fredholm (hm : 0 < m)
    (A B : Matrix ι ι C(HardySphere m, ℂ)) (hleft : B*A = 1) (hright : A*B = 1) :
    (sphereMatrixToeplitz A).IsFredholm := by
  exact fredholm_of_compact_parametrix (sphereMatrixToeplitz A) (sphereMatrixToeplitz B)
    (sphereMatrixToeplitz_inverse_defect hm B A hleft)
    (sphereMatrixToeplitz_inverse_defect hm A B hright)

end SphereMatrices

section FiniteOperatorSymbols

variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]

/-- The continuous matrix symbol in the fixed finite basis of the actual
stabilized fiber space. Its coefficients are taken from the given operator. -/
def operatorMatrixSymbol (U : HardySphere m → E →L[ℂ] E) (hU : Continuous U) :
    Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) C(HardySphere m, ℂ) :=
  fun i j => ⟨fun z => LinearMap.toMatrix (Module.finBasis ℂ E) (Module.finBasis ℂ E)
    (U z).toLinearMap i j, by
      let b := Module.finBasis ℂ E
      simp_rw [LinearMap.toMatrix_apply]
      change Continuous (fun z => b.repr (U z (b j)) i)
      have h := (continuous_apply i).comp
        (b.equivFun.toContinuousLinearEquiv.continuous.comp
          (hU.clm_apply (continuous_const (y := b j))))
      change Continuous (fun z => (b.equivFun (U z (b j))) i) at h
      simpa only [Module.Basis.equivFun_apply] using h⟩

theorem operatorMatrixSymbol_comp (U V : HardySphere m → E →L[ℂ] E)
    (hU : Continuous U) (hV : Continuous V) :
    operatorMatrixSymbol (fun z => (U z).comp (V z)) (hU.clm_comp hV) =
      operatorMatrixSymbol U hU * operatorMatrixSymbol V hV := by
  ext i j z
  change LinearMap.toMatrix (Module.finBasis ℂ E) (Module.finBasis ℂ E)
    ((U z).toLinearMap.comp (V z).toLinearMap) i j = _
  let b := Module.finBasis ℂ E
  rw [LinearMap.toMatrix_comp b b b (U z).toLinearMap (V z).toLinearMap]
  simp only [Matrix.mul_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,operatorMatrixSymbol,
    ContinuousMap.coe_mk,b]

theorem operatorMatrixSymbol_one :
    operatorMatrixSymbol (fun _ : HardySphere m => (1 : E →L[ℂ] E)) continuous_const = 1 := by
  ext i j z
  change LinearMap.toMatrix (Module.finBasis ℂ E) (Module.finBasis ℂ E)
    (LinearMap.id : E →ₗ[ℂ] E) i j = _
  rw [LinearMap.toMatrix_id]
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem operatorMatrixSymbol_of_pointwise_one (U : HardySphere m → E →L[ℂ] E)
    (hU : Continuous U) (hone : ∀z, U z=1) : operatorMatrixSymbol U hU=1 := by
  have he : U=(fun _ => (1 : E →L[ℂ] E)) := funext hone
  subst U
  exact operatorMatrixSymbol_one

/-- No inner product is imposed on the original stabilizing bundle fiber:
the matrix acts on a genuine Hilbert direct sum after taking its finite
coordinates. Pointwise two-sided invertibility is the only symbol input. -/
theorem operatorMatrixSymbol_fredholm (hm : 0 < m)
    (U V : HardySphere m → E →L[ℂ] E) (hU : Continuous U) (hV : Continuous V)
    (hleft : ∀ z, (V z).comp (U z) = 1) (hright : ∀ z, (U z).comp (V z) = 1) :
    (sphereMatrixToeplitz (operatorMatrixSymbol U hU)).IsFredholm := by
  exact sphereMatrixToeplitz_fredholm hm (operatorMatrixSymbol U hU) (operatorMatrixSymbol V hV)
    ((operatorMatrixSymbol_comp V U hV hU).symm.trans
      (operatorMatrixSymbol_of_pointwise_one _ _ hleft))
    ((operatorMatrixSymbol_comp U V hU hV).symm.trans
      (operatorMatrixSymbol_of_pointwise_one _ _ hright))

end FiniteOperatorSymbols

/-- The annihilator supplies the original antipodally equivariant symbol
and a Fredholm Toeplitz operator of that very symbol. The stabilizing fiber,
both pointwise inverse maps and all equivariance data are unchanged. -/
theorem exists_stableSignSymbol_fredholm {m : ℕ} (hm : 0 < m) (N : ℕ)
    (h : N • (FiniteProjectorBundle.kClass
      (complexTautologicalLine (EuclideanSpace ℂ (Fin m))) -
      FiniteProjectorBundle.kClass (FiniteProjectorBundle.trivial
        (B := ProjectiveTestPlane (EuclideanSpace ℂ (Fin m))) ℂ)) = 0) :
    ∃ T : FiniteProjectorBundle.{0,0} (ProjectiveTestPlane (EuclideanSpace ℂ (Fin m))),
    ∃ U V : HardySphere m →
      (((Fin N → ℂ) × T.space) →L[ℂ] ((Fin N → ℂ) × T.space)),
    ∃ hU : Continuous U, ∃ hV : Continuous V,
      (∀ z, (V z).comp (U z) = 1) ∧ (∀ z, (U z).comp (V z) = 1) ∧
      (∀ z a w, U (-z) (-a,w) = U z (a,w)) ∧
      (sphereMatrixToeplitz (operatorMatrixSymbol U hU)).IsFredholm := by
  obtain ⟨T,U,V,hU,hV,hleft,hright,hequiv⟩ := exists_stableSignSymbol N h
  exact ⟨T,U,V,hU,hV,hleft,hright,hequiv,
    operatorMatrixSymbol_fredholm hm U V hU hV hleft hright⟩

end CriticalEmbedding.SignedPencils.P02
