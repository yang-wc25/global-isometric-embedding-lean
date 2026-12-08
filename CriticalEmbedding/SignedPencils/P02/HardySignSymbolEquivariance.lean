import CriticalEmbedding.SignedPencils.P02.HardyAntipodalSymbol
import CriticalEmbedding.SignedPencils.P02.HilbertAmplification
import Mathlib.LinearAlgebra.Trace

/-!
# The stabilized sign symbol intertwines the two actual Hardy actions

The source action applies geometric antipodal pullback and then the
constant matrix of the fiber involution. The target action applies only
the pullback. The matrix of the fiber involution is computed in the same
basis as the continuous operator symbol. Its character counts the positive
stabilizing coordinates and the negative sign coordinates.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe v

section Matrices

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {m : ℕ}

def hardyMatrixAt (A : Matrix ι ι C(HardySphere m, ℂ)) (z : HardySphere m) : Matrix ι ι ℂ :=
  fun i j => A i j z

def hardyMatrixSignAction (m : ℕ) (S : Matrix ι ι ℂ) :
    HardyVectorSpace m ι →L[ℂ] HardyVectorSpace m ι :=
  matrixAmplification (fun i j => S i j • hardyAntipodal m)

@[simp] theorem hardyMatrixSignAction_apply (S : Matrix ι ι ℂ) (x : HardyVectorSpace m ι) (i : ι) :
    hardyMatrixSignAction m S x i = ∑ j, S i j • hardyAntipodal m (x j) :=
  matrixAmplification_apply _ _ _

theorem hardyMatrixSignAction_eq_finiteAmplification (m : ℕ) (S : Matrix ι ι ℂ) :
    hardyMatrixSignAction m S = finiteAmplificationAction S.mulVecLin (hardyAntipodal m) := by
  unfold finiteAmplificationAction hardyMatrixSignAction
  congr 1
  funext i j
  simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply]

theorem hardyMatrixSignAction_one_apply (x : HardyVectorSpace m ι) (i : ι) :
    hardyMatrixSignAction m (1 : Matrix ι ι ℂ) x i = hardyAntipodal m (x i) := by
  simp [hardyMatrixSignAction_apply, Matrix.one_apply, ite_smul]

theorem hardyMatrixSignAction_involution (m : ℕ) (S : Matrix ι ι ℂ) (hS : S*S = 1)
    (x : HardyVectorSpace m ι) :
    hardyMatrixSignAction m S (hardyMatrixSignAction m S x) = x := by
  rw [hardyMatrixSignAction_eq_finiteAmplification]
  apply finiteAmplificationAction_involution _ _ _ (hardyAntipodal_involution m) x
  intro q
  change (S.mulVecLin.comp S.mulVecLin) q = q
  rw [← Matrix.mulVecLin_mul,hS,Matrix.mulVecLin_one,LinearMap.id_apply]

theorem hardyMatrixSignAction_one_involution (m : ℕ) (x : HardyVectorSpace m ι) :
    hardyMatrixSignAction m (1 : Matrix ι ι ℂ) (hardyMatrixSignAction m 1 x) = x :=
  hardyMatrixSignAction_involution m 1 (one_mul _) x

private theorem sign_symbol_column (A : Matrix ι ι C(HardySphere m, ℂ)) (S : Matrix ι ι ℂ)
    (hA : ∀ z, hardyMatrixAt A (-z) * S = hardyMatrixAt A z) (i j : ι) :
    (∑ k, S k j • A i k) = (A i j).comp (hardySphereNeg m) := by
  apply ContinuousMap.ext
  intro z
  have h := congrFun (congrFun (hA (-z)) i) j
  rw [ContinuousMap.sum_apply]
  change (∑ k, S k j * A i k z) = A i j (-z)
  calc
    _ = ∑ k, A i k z * S k j := Finset.sum_congr rfl fun k _ => mul_comm _ _
    _ = _ := by simpa only [hardyMatrixAt, neg_neg, Matrix.mul_apply] using h

private theorem sign_toeplitz_column (A : Matrix ι ι C(HardySphere m, ℂ)) (S : Matrix ι ι ℂ)
    (hA : ∀ z, hardyMatrixAt A (-z) * S = hardyMatrixAt A z) (i j : ι) :
    (∑ k, S k j • sphereToeplitz m (A i k)) =
      sphereToeplitz m ((A i j).comp (hardySphereNeg m)) := by
  rw [← sign_symbol_column A S hA i j, map_sum]
  simp only [map_smul]

/-- The operator of the given symbol intertwines its source action with
the ordinary antipodal action on the target Hardy sum. -/
theorem sphereMatrixToeplitz_intertwines_sign (A : Matrix ι ι C(HardySphere m, ℂ))
    (S : Matrix ι ι ℂ) (hA : ∀ z, hardyMatrixAt A (-z) * S = hardyMatrixAt A z)
    (x : HardyVectorSpace m ι) :
    sphereMatrixToeplitz A (hardyMatrixSignAction m S x) =
      hardyMatrixSignAction m 1 (sphereMatrixToeplitz A x) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => sphereHardySpace m)).injective
  funext i
  let T : Matrix ι ι (sphereHardySpace m →L[ℂ] sphereHardySpace m) :=
    fun k j => sphereToeplitz m (A k j)
  have row (y : HardyVectorSpace m ι) (k : ι) :
      sphereMatrixToeplitz A y k = ∑ j,sphereToeplitz m (A k j) (y j) :=
    matrixAmplification_apply T y k
  calc
    _ = ∑ k,sphereToeplitz m (A i k) (hardyMatrixSignAction m S x k) := row _ i
    _ = hardyAntipodal m (∑ j,sphereToeplitz m (A i j) (x j)) := by
      simp only [hardyMatrixSignAction_apply,map_sum,map_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (fun L : sphereHardySpace m →L[ℂ] sphereHardySpace m =>
        L (hardyAntipodal m (x j))) (sign_toeplitz_column A S hA i j)
      calc
        _ = sphereToeplitz m ((A i j).comp (hardySphereNeg m)) (hardyAntipodal m (x j)) := by
          simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply] using h
        _ = _ := (DFunLike.congr_fun (hardyAntipodal_toeplitz (A i j)) (x j)).symm
    _ = _ := (congrArg (hardyAntipodal m) (row x i).symm).trans
      (hardyMatrixSignAction_one_apply (sphereMatrixToeplitz A x) i).symm

end Matrices

section Fiber

variable (N : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

abbrev StableSignFiber := (Fin N → ℂ) × E

abbrev StableSignCoord := Fin (Module.finrank ℂ (StableSignFiber N E))

def stableSourceFiberSign : Module.End ℂ (StableSignFiber N E) :=
  (-LinearMap.id : Module.End ℂ (Fin N → ℂ)).prodMap (LinearMap.id : Module.End ℂ E)

@[simp] theorem stableSourceFiberSign_apply (a : Fin N → ℂ) (w : E) :
    stableSourceFiberSign N E (a,w) = (-a,w) := rfl

def stableSourceSignMatrix : Matrix (StableSignCoord N E) (StableSignCoord N E) ℂ :=
  LinearMap.toMatrix (Module.finBasis ℂ (StableSignFiber N E)) (Module.finBasis ℂ (StableSignFiber N E))
    (stableSourceFiberSign N E)

theorem stableSourceSignMatrix_involution :
    stableSourceSignMatrix N E * stableSourceSignMatrix N E = 1 := by
  let b := Module.finBasis ℂ (StableSignFiber N E)
  have h : (stableSourceFiberSign N E).comp (stableSourceFiberSign N E) = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨a,w⟩
    simp only [LinearMap.comp_apply,stableSourceFiberSign_apply,neg_neg,LinearMap.id_apply]
  change LinearMap.toMatrix b b _ * LinearMap.toMatrix b b _ = 1
  rw [← LinearMap.toMatrix_comp,h,LinearMap.toMatrix_id]

theorem stableSourceSignMatrix_trace :
    (stableSourceSignMatrix N E).trace = (Module.finrank ℂ E : ℂ) - N := by
  unfold stableSourceSignMatrix
  rw [← LinearMap.trace_eq_matrix_trace,stableSourceFiberSign,LinearMap.trace_prodMap',
    map_neg,LinearMap.trace_id,LinearMap.trace_id]
  simp [sub_eq_add_neg,add_comm]

theorem stableTargetSignMatrix_trace :
    (1 : Matrix (StableSignCoord N E) (StableSignCoord N E) ℂ).trace =
      N + (Module.finrank ℂ E : ℂ) := by
  simp [StableSignCoord,StableSignFiber,Matrix.trace_one,Module.finrank_prod]

theorem stableSourceSignEnd_trace :
    LinearMap.trace ℂ _ (stableSourceSignMatrix N E).mulVecLin = (Module.finrank ℂ E : ℂ) - N :=
  (Matrix.trace_toLin'_eq _).trans (stableSourceSignMatrix_trace N E)

theorem stableTargetSignEnd_trace :
    LinearMap.trace ℂ _ (1 : Matrix (StableSignCoord N E) (StableSignCoord N E) ℂ).mulVecLin =
      N + (Module.finrank ℂ E : ℂ) :=
  (Matrix.trace_toLin'_eq _).trans (stableTargetSignMatrix_trace N E)

theorem operatorMatrixSymbol_stableSign {m : ℕ}
    (U : HardySphere m → StableSignFiber N E →L[ℂ] StableSignFiber N E) (hU : Continuous U)
    (hequiv : ∀ z a w, U (-z) (-a,w) = U z (a,w)) (z : HardySphere m) :
    hardyMatrixAt (operatorMatrixSymbol U hU) (-z) * stableSourceSignMatrix N E =
      hardyMatrixAt (operatorMatrixSymbol U hU) z := by
  let b := Module.finBasis ℂ (StableSignFiber N E)
  change LinearMap.toMatrix b b (U (-z)).toLinearMap * LinearMap.toMatrix b b (stableSourceFiberSign N E) =
    LinearMap.toMatrix b b (U z).toLinearMap
  rw [← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix b b)
  apply LinearMap.ext
  rintro ⟨a,w⟩
  exact hequiv z a w

theorem operatorMatrixSymbol_stableSign_intertwines {m : ℕ}
    (U : HardySphere m → StableSignFiber N E →L[ℂ] StableSignFiber N E) (hU : Continuous U)
    (hequiv : ∀ z a w, U (-z) (-a,w) = U z (a,w)) (x : HardyVectorSpace m (StableSignCoord N E)) :
    sphereMatrixToeplitz (operatorMatrixSymbol U hU) (hardyMatrixSignAction m (stableSourceSignMatrix N E) x) =
      hardyMatrixSignAction m 1 (sphereMatrixToeplitz (operatorMatrixSymbol U hU) x) :=
  sphereMatrixToeplitz_intertwines_sign _ _ (operatorMatrixSymbol_stableSign N E U hU hequiv) x

end Fiber

/-- The sign-line annihilator yields this Fredholm operator and these
intertwined involutions on its actual Hardy space. -/
theorem exists_stableSignToeplitz_equivariant {m : ℕ} (hm : 0 < m) (N : ℕ)
    (hann : N • (FiniteProjectorBundle.kClass (complexTautologicalLine (EuclideanSpace ℂ (Fin m))) -
      FiniteProjectorBundle.kClass (FiniteProjectorBundle.trivial
        (B := ProjectiveTestPlane (EuclideanSpace ℂ (Fin m))) ℂ)) = 0) :
    ∃ E : FiniteProjectorBundle.{0,0} (ProjectiveTestPlane (EuclideanSpace ℂ (Fin m))),
    ∃ U : HardySphere m → StableSignFiber N E.space →L[ℂ] StableSignFiber N E.space, ∃ hU : Continuous U,
      (sphereMatrixToeplitz (operatorMatrixSymbol U hU)).IsFredholm ∧
      ∀ x, sphereMatrixToeplitz (operatorMatrixSymbol U hU)
          (hardyMatrixSignAction m (stableSourceSignMatrix N E.space) x) =
        hardyMatrixSignAction m 1 (sphereMatrixToeplitz (operatorMatrixSymbol U hU) x) := by
  obtain ⟨E,U,V,hU,hV,hleft,hright,hequiv,hF⟩ := exists_stableSignSymbol_fredholm hm N hann
  exact ⟨E,U,hU,hF,operatorMatrixSymbol_stableSign_intertwines N E.space U hU hequiv⟩

#print axioms sphereMatrixToeplitz_intertwines_sign
#print axioms stableSourceSignEnd_trace
#print axioms exists_stableSignToeplitz_equivariant

end CriticalEmbedding.SignedPencils.P02
