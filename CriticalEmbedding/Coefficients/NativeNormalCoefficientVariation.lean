import CriticalEmbedding.Coefficients.OriginalPacketRankStrata
import CriticalEmbedding.Coefficients.OriginalHeldPencil
import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.Coefficients.MarkedDerivativeNaturality

/-! The physical transpose solution on the weak and measured rows.
Differentiation of a continued kernel stress is expressed in the
same normal coefficients, and commutes with a moving output frame. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private theorem functional_coordinate_sum {q : ℕ} (f : (Fin q → ℝ) →ₗ[ℝ] ℝ) (y : Fin q → ℝ) :
    f y=∑ i,f (Pi.single i 1)*y i := by
  classical
  have expand : (∑ i,y i • (Pi.single i 1 : Fin q → ℝ))=y := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    f y=f (∑ i,y i • (Pi.single i 1 : Fin q → ℝ)) := congrArg f expand.symm
    _=∑ i,f (Pi.single i 1)*y i := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

/-- A functional on all stresses has a unique physical output vector
if and only if it annihilates the actual kernel. -/
theorem packetNormalCoefficient_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {q : ℕ}
    (F : V →ₗ[ℝ] (Fin q → ℝ)) (onto : Surjective F) (L : V →ₗ[ℝ] ℝ) :
    (∃! a : Fin q → ℝ,∀ t,∑ i,a i*F t i=L t) ↔ ∀ t : F.ker,L t.val=0 := by
  classical
  constructor
  · rintro ⟨a,rep,_⟩ t
    rw [←rep t.val,show F t.val=0 from t.property]
    simp
  · intro kill
    obtain ⟨J,inv⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    have right (y : Fin q → ℝ) : F (J y)=y := DFunLike.congr_fun inv y
    let f := L.comp J
    let a (i : Fin q) := f (Pi.single i 1)
    have equation (t : V) : ∑ i,a i*F t i=L t := by
      have mem : t-J (F t)∈F.ker := by change F (t-J (F t))=0; rw [map_sub,right,sub_self]
      have zero := kill ⟨_,mem⟩
      change L (t-J (F t))=0 at zero
      rw [map_sub,sub_eq_zero] at zero
      exact (functional_coordinate_sum f (F t)).symm.trans zero.symm
    refine ⟨a,equation,?_⟩
    intro c hc
    funext i
    obtain ⟨t,ht⟩ := onto (Pi.single i (1:ℝ))
    have same := (hc t).trans (equation t).symm
    rw [ht] at same
    simpa [Pi.single_apply] using same

/-- The full tensor row for two intrinsic covectors, linear in the
original tensor. On the diagonal this is the native square reading. -/
abbrev packetPolarRow (x : M) (ξ η : TangentSpace IM x →L[ℝ] ℝ) : Old x →ₗ[ℝ] ℝ :=
  (((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x)).flip ξ).flip η)

section NormalCoefficients

variable {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r))
  (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)

/-- The weak part of a full normal coefficient vector in the actual
horizontal output basis. -/
def weakNormalCovector (a : Fin q → ℝ) : W →ₗ[ℝ] ℝ :=
  ∑ j : Fin r,a (names.symm (.inr (.inr j))) •
    (innerSL ℝ (basis ((EuclideanSpace.basisFun (Fin r) ℝ) j))).toLinearMap

/-- The measured part includes the pulse slot and every ordinary axis
with its actual position in the full output. -/
def paidNormalCovector (a : Fin q → ℝ) : (Fin (m+1) → ℝ) →ₗ[ℝ] ℝ :=
  (∑ i : Fin m,a (names.symm (.inl i)) • (LinearMap.proj i.castSucc)) +
    a (names.symm (.inr (.inl ()))) • (LinearMap.proj (Fin.last m))

theorem completeNormalCoefficient_split (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (a : Fin q → ℝ) (Q : V) :
    ∑ i,a i*packetStratumRows names basis G R Q i=
      paidNormalCovector names a (G Q)+weakNormalCovector names basis a (R Q) := by
  let f (j : Fin m ⊕ (Unit ⊕ Fin r)) := a (names.symm j)*packetStratumRows names basis G R Q (names.symm j)
  have reindex := names.sum_comp f
  change (∑ i,f (names i))=∑ j,f j at reindex
  have lhs : (∑ i,a i*packetStratumRows names basis G R Q i)=∑ j,f j := by
    simpa only [f,names.symm_apply_apply] using reindex
  rw [lhs,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [f,packetStratumRows,LinearMap.pi_apply,names.apply_symm_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Fintype.sum_unique,paidNormalCovector,weakNormalCovector,LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.coe_coe,innerSL_apply_apply] <;> abel

/-- On the held kernel only the physical weak coefficient remains.
Surjectivity of the actual material residual identifies it uniquely. -/
theorem weakNormalCovector_unique (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (onto : Surjective (R.domRestrict G.ker)) (L : V →ₗ[ℝ] ℝ) (a : Fin q → ℝ)
    (rep : ∀ Q,∑ i,a i*packetStratumRows names basis G R Q i=L Q) :
    (∀ Q : G.ker,weakNormalCovector names basis a (R Q.val)=L Q.val) ∧
    ∀ «λ₀» : W →ₗ[ℝ] ℝ,(∀ Q : G.ker,«λ₀» (R Q.val)=L Q.val) →
      «λ₀»=weakNormalCovector names basis a := by
  have fact (Q : G.ker) : weakNormalCovector names basis a (R Q.val)=L Q.val := by
    have h := (completeNormalCoefficient_split names basis G R a Q.val).symm.trans (rep Q.val)
    rw [show G Q.val=0 from Q.property,map_zero,zero_add] at h
    exact h
  refine ⟨fact,?_⟩
  intro «λ₀» test
  ext v
  obtain ⟨Q,rfl⟩ := onto v
  exact (test Q).trans (fact Q).symm

end NormalCoefficients

section Variation

variable {X V Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem continued_kernel_derivative (A : X → V →L[ℝ] Y) (Q : X → V) (x : X)
    (dA : X →L[ℝ] V →L[ℝ] Y) (dQ : X →L[ℝ] V) (hA : HasFDerivAt A dA x)
    (hQ : HasFDerivAt Q dQ x) (equation : ∀ᶠ t in 𝓝 x,A t (Q t)=0) (v : X) :
    (A x) (dQ v)+(dA v) (Q x)=0 := by
  have zero : HasFDerivAt (fun t => A t (Q t)) (0 : X →L[ℝ] Y) x :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:Y) x).congr_of_eventuallyEq equation
  exact DFunLike.congr_fun ((hA.clm_apply hQ).unique zero) v

/-- At the original kernel section, a moving normal change of basis
only multiplies the differentiated rows by its value at the point. -/
theorem continued_kernel_change_of_frame (A : X → V →L[ℝ] Y) (x : X) (Q : V)
    (dA : X →L[ℝ] V →L[ℝ] Y) (hA : HasFDerivAt A dA x) (zero : A x Q=0)
    (change : X → Y →L[ℝ] Z) (cont : ContinuousAt change x) :
    HasFDerivAt (fun t => change t (A t Q)) ((change x).comp (dA.flip Q)) x := by
  have col : HasFDerivAt (fun t => A t Q) (dA.flip Q) x := by
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hA.clm_apply (hasFDerivAt_const (𝕜:=ℝ) Q x)
  exact MarkedDerivativeNaturality.frame_at_zero (fun t => A t Q) (dA.flip Q) x col zero change cont

end Variation

/-- The two expressions for the physical derivative of the stress
pencil, with the actual solved coefficient vector in the finite
output. The parameter may vary in several material directions. -/
theorem original_normal_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : M) {q : ℕ} (ξ η : TangentSpace IM x →L[ℝ] ℝ) (A : X → Old x →L[ℝ] (Fin q → ℝ))
    (Q : X → Old x) (p : X) (dA : X →L[ℝ] Old x →L[ℝ] (Fin q → ℝ)) (dQ : X →L[ℝ] Old x)
    (hA : HasFDerivAt A dA p) (hQ : HasFDerivAt Q dQ p) (equation : ∀ᶠ t in 𝓝 p,A t (Q t)=0)
    (onto : Surjective (A p)) (right : ∀ t : (A p).ker,packetPolarRow x ξ η t.val=0) :
    ∃! e : Fin q → ℝ,(∀ t,∑ i,e i*(A p t) i=packetPolarRow x ξ η t) ∧
      ∀ v,-packetPolarRow x ξ η (dQ v)=∑ i,e i*(dA v (Q p)) i := by
  obtain ⟨e,rep,one⟩ := (packetNormalCoefficient_iff (A p).toLinearMap onto (packetPolarRow x ξ η)).mpr right
  refine ⟨e,⟨rep,?_⟩,fun e' he' => one e' he'.1⟩
  intro v
  have zero := continued_kernel_derivative A Q p dA dQ hA hQ equation v
  have swap : dA v (Q p)=-(A p (dQ v)) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans zero)
  rw [swap,←rep (dQ v)]
  simp [Finset.sum_neg_distrib]

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
