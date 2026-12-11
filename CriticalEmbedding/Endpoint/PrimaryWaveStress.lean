import CriticalEmbedding.Endpoint.PrimaryCovectorCutoff
import CriticalEmbedding.Endpoint.PrimaryGaussianRecursion
import CriticalEmbedding.Endpoint.PhysicalPrimaryCovector

/-!
# The original covariant stress of a complex primary covector

The real and imaginary coordinate columns define two real covector
representatives in the original Euclidean chart.  Their stress is read
through the same symmetric-square identification as the normal lift.
The connection matrix is evaluated at the observation point, together
with the moving stress rows; neither matrix is frozen at the site.
-/

noncomputable section
open Set Filter Function Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators TensorProduct Matrix

namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Phase1 CriticalEmbedding.Installation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)

private theorem primaryStress_ext (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (P Q : StrongDual ℝ S)
    (read : ∀ u v, P (j.symm (symmetricSquareProduct X u v)) =
      Q (j.symm (symmetricSquareProduct X u v))) : P = Q := by
  let LP := P.toLinearMap.comp j.symm.toLinearMap
  let LQ := Q.toLinearMap.comp j.symm.toLinearMap
  have lifted : LP.comp (symmetricSquareQuotient X) = LQ.comp (symmetricSquareQuotient X) := by
    apply TensorProduct.ext'
    intro u v
    exact read u v
  have same : LP = LQ := by
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun L : X ⊗[ℝ] X →ₗ[ℝ] ℝ => L t) lifted
  ext q
  have h := DFunLike.congr_fun same (j q)
  change P (j.symm (j q)) = Q (j.symm (j q)) at h
  simpa only [j.symm_apply_apply] using h

/-- The scalar product-rule term is exactly the mixed stress covector
already used by the physical pencil.  Its half-sum normalization comes
from the original symmetric-square quotient. -/
theorem cutoffStress_eq_mixed (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (χ : X → ℝ) (C : X → X) (x : X) :
    cutoffStress j χ C x = mixedStressCovector j (fderiv ℝ χ x)
      (InnerProductSpace.toDual ℝ X (C x)) := by
  apply primaryStress_ext j
  intro u v
  rw [cutoffStress,integerFeedbackStressRead_product,mixedStressCovector_apply,
    contractionKernelCovectorEval_apply,j.apply_symm_apply,contractionKernelQuotientMap_product]
  change ((1/2:ℝ)*(fderiv ℝ χ x u*inner ℝ (C x) v+inner ℝ (C x) u*fderiv ℝ χ x v)+
      (1/2:ℝ)*(fderiv ℝ χ x v*inner ℝ (C x) u+inner ℝ (C x) v*fderiv ℝ χ x u))/2 =
    fderiv ℝ χ x ((1/2:ℝ) • (inner ℝ (C x) u • v+inner ℝ (C x) v • u))
  simp only [map_smul,map_add,smul_eq_mul]
  ring

private theorem packetLeviCivita_add (G : X → Y) (C «D» : X → X) {x : X}
    (hc : DifferentiableAt ℝ C x) (hd : DifferentiableAt ℝ «D» x) :
    packetLeviCivitaForm G (fun y => C y+«D» y) x =
      packetLeviCivitaForm G C x+packetLeviCivitaForm G «D» x := by
  ext u v
  let A := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x
  change inner ℝ (fderiv ℝ (fun y => C y+«D» y) x u) v+
      inner ℝ (fderiv ℝ (fun y => C y+«D» y) x v) u-
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H u v))) (C x+«D» x) =
    (inner ℝ (fderiv ℝ C x u) v+inner ℝ (fderiv ℝ C x v) u-
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H u v))) (C x))+
    (inner ℝ (fderiv ℝ «D» x u) v+inner ℝ (fderiv ℝ «D» x v) u-
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint (H u v))) («D» x))
  rw [fderiv_fun_add hc hd]
  simp only [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right]
  ring

theorem homogeneousStress_add (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (C «D» : X → X) {x : X}
    (hc : DifferentiableAt ℝ C x) (hd : DifferentiableAt ℝ «D» x) :
    homogeneousStress j G (fun y => C y+«D» y) x =
      homogeneousStress j G C x+homogeneousStress j G «D» x := by
  simp only [homogeneousStress,packetLeviCivita_add G C «D» hc hd,map_add,smul_add]

@[simp] theorem homogeneousStress_zero (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (x : X) : homogeneousStress j G (fun _ => 0) x = 0 := by
  have h := homogeneousStress_add j G (fun _ => 0) (fun _ => 0) (x := x)
    (differentiableAt_const _) (differentiableAt_const _)
  simp only [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

/-- Linearity is asserted for the actual differentiated covector fields,
so the finite sum retains their first derivatives. -/
theorem homogeneousStress_finset_sum {A : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (s : Finset A) (C : A → X → X) (x : X)
    (regular : ∀ a∈s, DifferentiableAt ℝ (C a) x) :
    homogeneousStress j G (fun y => ∑ a∈s,C a y) x =
      ∑ a∈s,homogeneousStress j G (C a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [homogeneousStress_add j G (C a) (fun y => ∑ b∈s,C b y)
      (regular a (Finset.mem_insert_self _ _))
      (DifferentiableAt.fun_sum (fun b hb => regular b (Finset.mem_insert_of_mem hb))),
      ih (fun b hb => regular b (Finset.mem_insert_of_mem hb))]

/-- Riesz representative in the fixed original chart, including when
the coordinate set is empty. -/
def primaryRealCovector (a : X → Fin n → ℝ) (x : X) : X :=
  ∑ i, a x i • EuclideanSpace.basisFun (Fin n) ℝ i

theorem primaryRealCovector_eq (a : X → Fin n → ℝ) (x : X) :
    primaryRealCovector a x = WithLp.toLp 2 (a x) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 (a x))

/-- These are the two real covectors whose normal positions are
reconstructed. Complexification changes neither the base metric nor
the real connection of the prescribed physical comparison map. -/
def primaryRealPart (c : X → Fin n → ℂ) : X → X :=
  primaryRealCovector (fun x i => (c x i).re)

def primaryImagPart (c : X → Fin n → ℂ) : X → X :=
  primaryRealCovector (fun x i => (c x i).im)

def complexCovectorStress (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (c : X → Fin n → ℂ) (x : X) (q : S) : ℂ :=
  (homogeneousStress j G (primaryRealPart c) x q : ℂ)+
    Complex.I*(homogeneousStress j G (primaryImagPart c) x q : ℂ)

theorem primaryRealPart_differentiable (c : X → Fin n → ℂ) (x : X)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => c y i) x) :
    DifferentiableAt ℝ (primaryRealPart c) x := by
  unfold primaryRealPart primaryRealCovector
  apply DifferentiableAt.fun_sum
  intro i _
  exact (Complex.reCLM.differentiableAt.comp x (regular i)).smul (differentiableAt_const _)

theorem primaryImagPart_differentiable (c : X → Fin n → ℂ) (x : X)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => c y i) x) :
    DifferentiableAt ℝ (primaryImagPart c) x := by
  unfold primaryImagPart primaryRealCovector
  apply DifferentiableAt.fun_sum
  intro i _
  exact (Complex.imCLM.differentiableAt.comp x (regular i)).smul (differentiableAt_const _)

theorem primaryRealPart_smooth (c : X → Fin n → ℂ) (regular : ∀ i,ContDiff ℝ ∞ (fun x => c x i)) :
    ContDiff ℝ ∞ (primaryRealPart c) := by
  unfold primaryRealPart primaryRealCovector
  apply ContDiff.sum
  intro i _
  exact (Complex.reCLM.contDiff.comp (regular i)).smul contDiff_const

theorem primaryImagPart_smooth (c : X → Fin n → ℂ) (regular : ∀ i,ContDiff ℝ ∞ (fun x => c x i)) :
    ContDiff ℝ ∞ (primaryImagPart c) := by
  unfold primaryImagPart primaryRealCovector
  apply ContDiff.sum
  intro i _
  exact (Complex.imCLM.contDiff.comp (regular i)).smul contDiff_const

private theorem coordinate_dual_apply (i : Fin n) (v : X) :
    (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)) v = v i :=
  EuclideanSpace.basisFun_inner (𝕜 := ℝ) («ι» := Fin n) v i

/-- Expansion of the actual first derivative covector, rather than a
separately selected array of derivative coordinates. -/
theorem primaryDerivative_coordinates (l : StrongDual ℝ X) :
    l = ∑ i, l (EuclideanSpace.basisFun (Fin n) ℝ i) •
      InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  ext v
  simp only [_root_.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,coordinate_dual_apply]
  calc
    l v = l (∑ i, v i • EuclideanSpace.basisFun (Fin n) ℝ i) :=
      congrArg l ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
    _ = ∑ i, l (EuclideanSpace.basisFun (Fin n) ℝ i)*v i := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

private theorem mixed_first_coordinates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (l b : StrongDual ℝ X) (q : S) :
    mixedStressCovector j l b q =
      ∑ i, l (EuclideanSpace.basisFun (Fin n) ℝ i)*mixedStressCovector j
        (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)) b q := by
  rw [mixedStressCovector_apply]
  nth_rw 1 [primaryDerivative_coordinates l]
  simp only [_root_.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mixedStressCovector_apply]

/-- Complete coordinate formula for the real covariant stress.  The
constant coordinate fields contribute precisely the original Christoffel
matrix; their coefficients are the value of the same covector field. -/
theorem homogeneousStress_coordinates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (a : X → Fin n → ℝ) (x : X)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => a y i) x) (q : S) :
    homogeneousStress j G (primaryRealCovector a) x q =
      ∑ i, (a x i*homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x q+
        ∑ l, fderiv ℝ (fun y => a y i) x (EuclideanSpace.basisFun (Fin n) ℝ l)*
          mixedStressCovector j (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l))
            (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)) q) := by
  have reg (i : Fin n) : DifferentiableAt ℝ (fun y => a y i • EuclideanSpace.basisFun (Fin n) ℝ i) x :=
    (regular i).smul (differentiableAt_const _)
  change homogeneousStress j G (fun y => ∑ i, a y i • EuclideanSpace.basisFun (Fin n) ℝ i) x q = _
  rw [homogeneousStress_finset_sum j G Finset.univ _ x (fun i _ => reg i)]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [homogeneousStress_cutoff j G (fun y => a y i)
    (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) (regular i) (differentiableAt_const _),
    cutoffStress_eq_mixed,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  rw [mixed_first_coordinates] <;> rfl

/-- The same formula before taking either real part. Every complex
derivative below is the genuine real Frechet derivative of its entry. -/
theorem complexCovectorStress_coordinates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (c : X → Fin n → ℂ) (x : X)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => c y i) x) (q : S) :
    complexCovectorStress j G c x q =
      ∑ i, (c x i*(homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x q : ℂ)+
        ∑ l, fderiv ℝ (fun y => c y i) x (EuclideanSpace.basisFun (Fin n) ℝ l)*
          (mixedStressCovector j (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l))
            (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ i)) q : ℂ)) := by
  have regR (i : Fin n) : DifferentiableAt ℝ (fun y => (c y i).re) x := Complex.reCLM.differentiableAt.comp x (regular i)
  have regI (i : Fin n) : DifferentiableAt ℝ (fun y => (c y i).im) x := Complex.imCLM.differentiableAt.comp x (regular i)
  have dR (i : Fin n) : fderiv ℝ (fun y => (c y i).re) x =
      Complex.reCLM.comp (fderiv ℝ (fun y => c y i) x) :=
    (Complex.reCLM.hasFDerivAt.comp x (regular i).hasFDerivAt).fderiv
  have dI (i : Fin n) : fderiv ℝ (fun y => (c y i).im) x =
      Complex.imCLM.comp (fderiv ℝ (fun y => c y i) x) :=
    (Complex.imCLM.hasFDerivAt.comp x (regular i).hasFDerivAt).fderiv
  unfold complexCovectorStress primaryRealPart primaryImagPart
  rw [homogeneousStress_coordinates j G _ x regR,homogeneousStress_coordinates j G _ x regI]
  have sum_re (f : Fin n → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
    map_sum Complex.reCLM f Finset.univ
  have sum_im (f : Fin n → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
    map_sum Complex.imCLM f Finset.univ
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,sum_re,sum_im,
      dR,dI,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
      zero_mul,mul_zero,one_mul,zero_add,add_zero,sub_zero]

/-- The differential part is measured in the exact moving rows used by
the finite primary transport.  This is an identity of the original
Levi-Civita stress, not a definition of a replacement operator. -/
theorem complexCovectorStress_matrix {κ : Type*} [Fintype κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (rows : X → κ → S)
    (c : X → Fin n → ℂ) (x : X)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => c y i) x) (a : κ) :
    complexCovectorStress j G c x (rows x a) =
      (physicalConnectionMatrix j G rows x *ᵥ c x) a+
        ∑ l, (physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x *ᵥ
            (fun i => fderiv ℝ (fun y => c y i) x (EuclideanSpace.basisFun (Fin n) ℝ l))) a := by
  rw [complexCovectorStress_coordinates j G c x regular]
  simp only [physicalConnectionMatrix,physicalKernelSymbol,Matrix.mulVec,dotProduct,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The carrier covector and the coordinate directions are entries of
the same original mixed-stress symbol. -/
theorem physicalKernelSymbol_coordinates {κ : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (rows : X → κ → S)
    (ξ : StrongDual ℝ X) (x : X) (a : κ) (i : Fin n) :
    physicalKernelSymbol j rows ξ x a i =
      ∑ l, (ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
        physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x a i := by
  change (mixedStressCovector j ξ _ (rows x a):ℂ) = _
  rw [mixed_first_coordinates]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,physicalKernelSymbol]

theorem physicalKernelSymbol_mulVec {κ : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (rows : X → κ → S)
    (ξ : StrongDual ℝ X) (x : X) (a : κ) (v : Fin n → ℂ) :
    (physicalKernelSymbol j rows ξ x *ᵥ v) a =
      ∑ l, (ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
        (physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x *ᵥ v) a := by
  change (∑ i, physicalKernelSymbol j rows ξ x a i*v i) = _
  calc
    _ = ∑ i, (∑ l, (ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*
        physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x a i)*v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [physicalKernelSymbol_coordinates]
    _ = _ := by
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

theorem primaryWaveValue_mul {A : Type*} (t b : ℂ) (f : A → ℂ) (vs : List A) :
    waveValue t (fun a => b*f a) vs = b*waveValue t f vs := by
  induction vs with
  | nil => simp [waveValue]
  | cons a vs ih => simp only [waveValue,ih,smul_eq_mul]; ring

theorem primaryWaveValue_add {A : Type*} (t : ℂ) (f g : A → ℂ) (vs : List A) :
    waveValue t (fun a => f a+g a) vs = waveValue t f vs+waveValue t g vs := by
  induction vs with
  | nil => simp [waveValue]
  | cons a vs ih => simp only [waveValue,ih,smul_eq_mul]; ring

theorem primaryWaveValue_sum {A J : Type*} [Fintype J]
    (t : ℂ) (f : J → A → ℂ) (vs : List A) :
    waveValue t (fun a => ∑ i, f i a) vs = ∑ i,waveValue t (f i) vs := by
  induction vs with
  | nil => simp [waveValue]
  | cons a vs ih => simp only [waveValue,ih,smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]

theorem physical_stress_algebra {κ : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (rows : X → κ → S)
    (ξ : StrongDual ℝ X) (x : X) (a : κ) (t phase : ℂ)
    (v : Fin n → ℂ) (u : Fin n → Fin n → ℂ) :
    (physicalConnectionMatrix j G rows x *ᵥ (fun i => t^4*phase*v i)) a+
        ∑ l, (physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x *ᵥ
          (fun i => t^2*phase*(Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*v i+t*u l i))) a =
      t^2*phase*(Complex.I*(physicalKernelSymbol j rows ξ x *ᵥ v) a+
        t*(∑ l, (physicalKernelSymbol j rows
          (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x *ᵥ u l) a)+
        t^2*(physicalConnectionMatrix j G rows x *ᵥ v) a) := by
  let «D» := fun l => physicalKernelSymbol j rows
    (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l)) x
  have connection : (physicalConnectionMatrix j G rows x *ᵥ (fun i => t^4*phase*v i)) a =
      t^2*phase*(t^2*(physicalConnectionMatrix j G rows x *ᵥ v) a) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have direction (l : Fin n) :
      («D» l *ᵥ (fun i => t^2*phase*(Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*v i+t*u l i))) a =
        t^2*phase*(Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*(«D» l *ᵥ v) a+
          t*(«D» l *ᵥ u l) a) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  change _+(∑ l, («D» l *ᵥ _) a) = _
  rw [connection]
  simp_rw [direction]
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have carrier : (∑ l, Complex.I*(ξ (EuclideanSpace.basisFun (Fin n) ℝ l):ℂ)*(«D» l *ᵥ v) a) =
      Complex.I*(physicalKernelSymbol j rows ξ x *ᵥ v) a := by
    rw [physicalKernelSymbol_mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  rw [carrier,← Finset.mul_sum]
  ring

theorem observedStress_waveValue {κ : Type*}
    (m d : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z x : X)
    (car conn : X → Matrix κ (Fin n) ℂ) (dir : Fin n → X → Matrix κ (Fin n) ℂ)
    (vs : List (PolynomialColumn n)) (a : κ) :
    waveValue (d:ℂ) (fun f => observedStress m d H z x car conn dir f a) vs =
      Complex.I*(car (primaryObserver m z d x) *ᵥ
        (fun i => waveValue (d:ℂ) (fun f => MvPolynomial.eval (fun l => (x l:ℂ)) (f i)) vs)) a+
      (d:ℂ)*(∑ l, (dir l (primaryObserver m z d x) *ᵥ
        (fun i => waveValue (d:ℂ) (fun f => MvPolynomial.eval (fun q => (x q:ℂ)) (envelopeRow m H l (f i))) vs)) a)+
      (d:ℂ)^2*(conn (primaryObserver m z d x) *ᵥ
        (fun i => waveValue (d:ℂ) (fun f => MvPolynomial.eval (fun l => (x l:ℂ)) (f i)) vs)) a := by
  simp only [observedStress,primaryObserver,Matrix.mulVec,dotProduct,
    primaryWaveValue_add,primaryWaveValue_mul,primaryWaveValue_sum]

/-- The full finite primary is measured by the original Levi-Civita
stress. Its d⁴ prefactor leaves exactly d² times the complex Gaussian
carrier, multiplying the same unfrozen operator used in the recursion.
The polynomial list, rows and connection all remain unchanged. -/
theorem finitePrimaryCovector_stress {κ : Type*} [Fintype κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (rows : X → κ → S)
    (m d : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X) (z x : X)
    (vs : List (PolynomialColumn n)) (hm : 0<m) (hd : 0<d) (symmetric : H.transpose=H) (a : κ) :
    complexCovectorStress j G (finitePrimaryCovector m H ξ z d vs)
        (primaryObserver m z d x) (rows (primaryObserver m z d x) a) =
      (d:ℂ)^2*primaryCarrier H ξ z d (primaryObserver m z d x)*
        waveValue (d:ℂ) (fun f => observedStress m d H z x (physicalKernelSymbol j rows ξ)
          (physicalConnectionMatrix j G rows)
          (fun l => physicalKernelSymbol j rows
            (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l))) f a) vs := by
  rw [complexCovectorStress_matrix j G rows _ _
    (fun i => (finitePrimaryCovector_smooth_component m H ξ z d vs i).differentiable (by simp) _)]
  have hcov : finitePrimaryCovector m H ξ z d vs (primaryObserver m z d x) =
      fun i => (d:ℂ)^4 * primaryCarrier H ξ z d (primaryObserver m z d x) *
        waveValue (d:ℂ) (fun f => MvPolynomial.eval (fun j => (x j:ℂ)) (f i)) vs :=
    funext (finitePrimaryCovector_at_observer m H ξ z d vs hm hd x)
  simp only [hcov,
    finitePrimaryCovector_fderiv_at_observer m H ξ z d vs hm hd symmetric,
    primaryWaveValue_add,primaryWaveValue_mul]
  rw [observedStress_waveValue]
  exact physical_stress_algebra j G rows ξ (primaryObserver m z d x) a (d:ℂ)
    (primaryCarrier H ξ z d (primaryObserver m z d x)) _ _

/-- Exact high-order cancellation for the genuine physical covector.
The carrier is retained; in particular its Gaussian decay is not
replaced by a unit-modulus assertion. -/
theorem finitePrimaryCovector_stress_factor {κ : Type*} [Fintype κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (rows : X → κ → S)
    (Sorder : ℕ) (m d b : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X) (z x : X)
    (vs : List (PolynomialColumn n)) (hm : 0<m) (hd : 0<d) (hb : 0<b)
    (symmetric : H.transpose=H) (len : vs.length=Sorder+1) :
    let car := physicalKernelSymbol j rows ξ
    let conn := physicalConnectionMatrix j G rows
    let dir := fun l => physicalKernelSymbol j rows
      (InnerProductSpace.toDual ℝ X (EuclideanSpace.basisFun (Fin n) ℝ l))
    let P := stressOperators m H z car conn dir
    CoefficientsVanish P vs → ∀ a,
      let q := fun f => observedStress m d H z x car conn dir f a
      let tails := observedTail (d:ℂ) q
        (fun k f => MvPolynomial.eval (fun i => (x i:ℂ)) (P k f a))
      complexCovectorStress j G (finitePrimaryCovector m H ξ z d vs)
          (primaryObserver m z d x) (rows (primaryObserver m z d x) a) =
        primaryCarrier H ξ z d (primaryObserver m z d x)*
          (((d:ℂ)^2*((d:ℂ)/(b:ℂ))^Sorder)*
            ((b:ℂ)^Sorder*(d:ℂ)*tailValue tails 1 vs)) := by
  intro car conn dir P cancel a q tails
  rw [finitePrimaryCovector_stress j G rows m d H ξ z x vs hm hd symmetric]
  have factor := observedStress_factor Sorder m hd hb (d^2) H z x car conn dir vs len cancel a
  change ((d^2:ℝ):ℂ)*waveValue (d:ℂ) q vs =
    (((d^2:ℝ):ℂ)*((d:ℂ)/(b:ℂ))^Sorder)*((b:ℂ)^Sorder*(d:ℂ)*tailValue tails 1 vs) at factor
  rw [Complex.ofReal_pow] at factor
  calc
    _ = primaryCarrier H ξ z d (primaryObserver m z d x)*((d:ℂ)^2*waveValue (d:ℂ) q vs) := by ring
    _ = _ := congrArg (fun v : ℂ => primaryCarrier H ξ z d (primaryObserver m z d x)*v) factor

@[simp] theorem complexCovectorStress_re (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (c : X → Fin n → ℂ) (x : X) (q : S) :
    (complexCovectorStress j G c x q).re = homogeneousStress j G (primaryRealPart c) x q := by
  simp [complexCovectorStress]

@[simp] theorem complexCovectorStress_im (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (c : X → Fin n → ℂ) (x : X) (q : S) :
    (complexCovectorStress j G c x q).im = homogeneousStress j G (primaryImagPart c) x q := by
  simp [complexCovectorStress]

/-- Both real channels are reconstructed using the original material
row and its Riesz right inverse. Their actual metric derivatives read
the real and imaginary parts of the complex stress at the very same
projected symmetric tensor. This applies also to the empty list. -/
theorem finitePrimaryCovector_metric_derivatives {k : ℕ}
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (nonzero : μ≠0)
    (G : X → Y) (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    (m d : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X) (z : X)
    (vs : List (PolynomialColumn n)) {Ω : Set X} (op : IsOpen Ω)
    (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x∈Ω,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ y∈Ω,∀ v : E k,
      frame y (strength y v)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) :
    let c := finitePrimaryCovector m H ξ z d vs
    let B := physicalMaterialShapeRow j μ G frame strength
    let R := fun x => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
    let VR := reconstructedPosition j μ G (primaryRealPart c) frame strength
    let VI := reconstructedPosition j μ G (primaryImagPart c) frame strength
    ContDiffOn ℝ ∞ VR Ω ∧ ContDiffOn ℝ ∞ VI Ω ∧ ∀ x∈Ω,∀ u v : X,
      let t := j.symm (symmetricSquareProduct X u v)
      let q := t-R x (B x t)
      q∈(B x).ker ∧
        HasDerivAt (fun a : ℝ => inducedMetric (I:=𝓘(ℝ,X)) (fun y => G y+a • VR y) x
          ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm v))
          (2*μ*(complexCovectorStress j G c x q).re) 0 ∧
        HasDerivAt (fun a : ℝ => inducedMetric (I:=𝓘(ℝ,X)) (fun y => G y+a • VI y) x
          ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm v))
          (2*μ*(complexCovectorStress j G c x q).im) 0 := by
  intro c B R VR VI
  have smooth := finitePrimaryCovector_smooth_component m H ξ z d vs
  obtain ⟨realSmooth,realMetric⟩ := original_primary_metric_projection j μ α nonzero G
    (primaryRealPart c) frame strength op source imm
    (primaryRealPart_smooth c smooth).contDiffOn hf hs normal
  obtain ⟨imagSmooth,imagMetric⟩ := original_primary_metric_projection j μ α nonzero G
    (primaryImagPart c) frame strength op source imm
    (primaryImagPart_smooth c smooth).contDiffOn hf hs normal
  refine ⟨realSmooth,imagSmooth,?_⟩
  intro x hx u v
  obtain ⟨inKernel,realDerivative⟩ := realMetric x hx u v
  obtain ⟨_,imagDerivative⟩ := imagMetric x hx u v
  exact ⟨inKernel,by simpa only [complexCovectorStress_re] using realDerivative,
    by simpa only [complexCovectorStress_im] using imagDerivative⟩

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
