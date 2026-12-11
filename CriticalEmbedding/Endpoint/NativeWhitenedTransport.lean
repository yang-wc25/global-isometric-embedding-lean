import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.PrimaryWaveStress
import CriticalEmbedding.Endpoint.PhysicalPrimaryCovector

/-!
# Real whitening of the actual primary stress transport

The change of independent variable is the real positive square root of the
imaginary Hessian. Amplitudes still have their original physical cotangent
components. In this trivialization the direction symbol transforms by the
forward real matrix, spatial derivatives by its inverse, and the connection
is evaluated at the inverse image of the observation. All three matrices
therefore operate on the same component column and use the same left rows.
-/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle Matrix MvPolynomial
open scoped Topology ContDiff BigOperators ComplexOrder MatrixOrder ComplexConjugate Matrix Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Paper

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "MatR" => Matrix I₀ I₀ ℝ
local notation "MatC" => Matrix I₀ I₀ ℂ

/-- Scalar extension of a real change of independent variable. -/
def realMatrixC (A : MatR) : MatC := A.map Complex.ofRealHom

theorem realMatrixC_mul (A B : MatR) : realMatrixC (A*B) = realMatrixC A*realMatrixC B :=
  Matrix.map_mul

theorem realMatrixC_transpose (A : MatR) : realMatrixC A.transpose = (realMatrixC A).transpose := rfl

theorem realMatrixC_real (A : MatR) : conjugateMatrix (realMatrixC A) = realMatrixC A := by
  ext i j
  exact Complex.conj_ofReal _

theorem native_phase_difference (H : MatC) :
    H-conjugateMatrix H = (2*Complex.I) • phaseImaginaryWeight H := by
  ext i j
  change H i j-conj (H i j) = (2*Complex.I)*((H i j).im:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

private theorem conjugateProduct {«ι» κ τ : Type*} [Fintype κ] (A : Matrix «ι» κ ℂ) (B : Matrix κ τ ℂ) :
    conjugateMatrix (A*B) = conjugateMatrix A * conjugateMatrix B := by
  ext i j
  simp [conjugateMatrix,Matrix.mul_apply]

/-- Matrix and inverse of the actual real coframe. -/
def nativeRoot (H : MatC) : MatR := CFC.sqrt (realDampingMatrix H)

def nativeBack (H : MatC) : MatR := (nativeRoot H)⁻¹

def whitenedHessian (H : MatC) : MatC :=
  (realMatrixC (nativeBack H)).transpose * H * realMatrixC (nativeBack H)

theorem nativeRoot_symm (H : MatC) : (nativeRoot H).transpose = nativeRoot H :=
  (CFC.sqrt_nonneg (realDampingMatrix H)).posSemidef.isHermitian.isSymm

theorem nativeRoot_prod (H : MatC) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    nativeRoot H * nativeRoot H = realDampingMatrix H := by
  simpa only [nativeRoot,pow_two] using
    CFC.sq_sqrt (realDampingMatrix H) (realDampingMatrix_pos H hs hp).posSemidef.nonneg

theorem nativeRoot_unit (H : MatC) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    IsUnit (nativeRoot H).det := by
  apply isUnit_iff_ne_zero.mpr
  rw [nativeRoot,dampingSqrt_det _ (realDampingMatrix_pos H hs hp)]
  exact (Real.sqrt_pos.mpr (realDampingMatrix_pos H hs hp).det_pos).ne'

theorem nativeRoot_back (H : MatC) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    realMatrixC (nativeRoot H)*realMatrixC (nativeBack H) = 1 ∧
    realMatrixC (nativeBack H)*realMatrixC (nativeRoot H) = 1 := by
  have unit := nativeRoot_unit H hs hp
  constructor
  · rw [← realMatrixC_mul,nativeBack,Matrix.mul_nonsing_inv _ unit]
    simp [realMatrixC]
  · rw [← realMatrixC_mul,nativeBack,Matrix.nonsing_inv_mul _ unit]
    simp [realMatrixC]

theorem nativeRoot_weight (H : MatC) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef) :
    (realMatrixC (nativeRoot H)).transpose*realMatrixC (nativeRoot H) = phaseImaginaryWeight H := by
  rw [← realMatrixC_transpose,nativeRoot_symm,← realMatrixC_mul,nativeRoot_prod H hs hp]
  rfl

theorem whitenedHessian_symm (H : MatC) (hs : H.transpose = H) :
    (whitenedHessian H).transpose = whitenedHessian H := by
  simp only [whitenedHessian,Matrix.transpose_mul,Matrix.transpose_transpose,hs,Matrix.mul_assoc]

/-- The normalized mass parameter in the recursion is exactly one.
Positive definiteness of the original Hessian produces this identity. -/
theorem whitenedHessian_imaginary (H : MatC) (hs : H.transpose = H)
    (hp : (phaseImaginaryWeight H).PosDef) :
    whitenedHessian H - conjugateMatrix (whitenedHessian H) =
      (2*(1:ℂ)*Complex.I) • (1:MatC) := by
  let A := realMatrixC (nativeRoot H)
  let Q := realMatrixC (nativeBack H)
  have inv : A*Q=1 := (nativeRoot_back H hs hp).1
  have dual : Q.transpose*A.transpose=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_one] using congrArg Matrix.transpose inv
  have qbar : conjugateMatrix Q.transpose = Q.transpose :=
    realMatrixC_real (nativeBack H).transpose
  change Q.transpose*H*Q-conjugateMatrix (Q.transpose*H*Q) = _
  rw [conjugateProduct,conjugateProduct,qbar,realMatrixC_real,← Matrix.sub_mul,← Matrix.mul_sub,
    native_phase_difference,Matrix.mul_smul,Matrix.smul_mul,← nativeRoot_weight H hs hp]
  change (2*Complex.I) • (Q.transpose*(A.transpose*A)*Q) = _
  have ident : Q.transpose*(A.transpose*A)*Q=1 := by
    rw [← Matrix.mul_assoc,dual,Matrix.one_mul,inv]
  rw [ident,mul_one]

/-- The whitened position columns are forward vectors. Their conjugate
dual columns use the inverse transpose of the very same real matrix. -/
theorem whitenedHessian_interpolation (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    {κ : Type*} (X F : Matrix I₀ κ ℂ) (hF : H*X=F) :
    whitenedHessian H*(realMatrixC (nativeRoot H)*X) = (realMatrixC (nativeBack H)).transpose*F := by
  let Q := realMatrixC (nativeBack H)
  let A := realMatrixC (nativeRoot H)
  have inv : Q*A=1 := (nativeRoot_back H hs hp).2
  change (Q.transpose*H*Q)*(A*X)=Q.transpose*F
  calc
    _ = Q.transpose*H*((Q*A)*X) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [inv,Matrix.one_mul,Matrix.mul_assoc,hF]

/-- The complete two by two Hermitian Gram agrees with the original
P04 spectral matrix. No square root in the complex amplitude space
needs to be chosen again. -/
theorem nativeRoot_gram (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (X : Matrix I₀ (Fin 2) ℂ) :
    twoColumnGram (realMatrixC (nativeRoot H)*X) =
      twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H) X) := by
  let A := realMatrixC (nativeRoot H)
  have adj : A.conjTranspose=A.transpose := by
    ext i j
    exact Complex.conj_ofReal _
  rw [sqrtWeightedColumns_gram _ hp.posSemidef]
  change (A*X).conjTranspose*(A*X) = _
  rw [Matrix.conjTranspose_mul,adj]
  calc
    _ = X.conjTranspose*(A.transpose*A)*X := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [show A.transpose*A=phaseImaginaryWeight H from nativeRoot_weight H hs hp]

theorem nativeRoot_spectrum (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (X : Matrix I₀ (Fin 2) ℂ) :
    let U := realMatrixC (nativeRoot H)*X
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
    gramCross U=gramCross Z ∧ gramDet U=gramDet Z ∧
      spectralRatio (gramCross U) (gramDet U)=spectralRatio (gramCross Z) (gramDet Z) := by
  intro U Z
  have h := nativeRoot_gram H hs hp X
  have cross : gramCross U=gramCross Z := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  have det : gramDet U=gramDet Z := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.det.re) h
  exact ⟨cross,det,by rw [cross,det]⟩

section Readings

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- Transform the independent direction slot. The output row and the
physical cotangent index of each input column have not moved. -/
def directionChange (A : MatR) («D» : I₀ → Matrix κ ν ℂ) (i : I₀) : Matrix κ ν ℂ :=
  fun a j => ∑ t, (A i t:ℂ)*«D» t a j

theorem symbolColumns_directionChange (A : MatR) («D» : I₀ → Matrix κ ν ℂ) (B : ν → ℂ) :
    symbolColumns (directionChange A «D») B = symbolColumns «D» B*(realMatrixC A).transpose := by
  ext a i
  change (∑ j,(∑ t,(A i t:ℂ)*«D» t a j)*B j) = ∑ t,(∑ j,«D» t a j*B j)*(A i t:ℂ)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem projected_directionChange (A : MatR) («D» : I₀ → Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) :
    (L*symbolColumns (directionChange A «D») B).transpose =
      realMatrixC A*(L*symbolColumns «D» B).transpose := by
  rw [symbolColumns_directionChange,← Matrix.mul_assoc,Matrix.transpose_mul,Matrix.transpose_transpose]

/-- The source index of the derivative is a dual index. The direction
and derivative transformations therefore give the two sides of the
same physical interpolation in the elected real coordinates. -/
theorem whitened_projected_interpolation (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    («D» T : I₀ → Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (h : H*(L*symbolColumns «D» B).transpose = -(L*symbolColumns T B).transpose) :
    whitenedHessian H*(L*symbolColumns (directionChange (nativeRoot H) «D») B).transpose =
      -(L*symbolColumns (directionChange (nativeBack H).transpose T) B).transpose := by
  rw [projected_directionChange,projected_directionChange,realMatrixC_transpose]
  simpa only [Matrix.mul_neg] using whitenedHessian_interpolation H hs hp _ _ h

theorem directionChange_real (A : MatR) («D» : I₀ → Matrix κ ν ℂ)
    (realD : ∀ i a j, conj («D» i a j)=«D» i a j) (i : I₀) (a : κ) (j : ν) :
    conj (directionChange A «D» i a j)=directionChange A «D» i a j := by
  simp [directionChange,map_sum,map_mul,realD]

end Readings

section PhysicalCoordinates

/-- This equivalence acts on real tangent directions of the original
material chart. Its inverse is used when reading functions there. -/
def physicalCoframe (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef) : X₀ ≃L[ℝ] X₀ :=
  nativeDampingSqrt (realDampingMatrix H) (realDampingMatrix_pos H hs hp)

theorem physicalCoframe_apply (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    WithLp.ofLp (physicalCoframe H hs hp x) = nativeRoot H *ᵥ WithLp.ofLp x := by
  have h := congrArg (fun L : X₀ →ₗ[ℝ] X₀ => L x)
    (nativeDampingSqrt_matrix _ (realDampingMatrix_pos H hs hp))
  exact congrArg WithLp.ofLp h

theorem physicalCoframe_back (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef) (x : X₀) :
    WithLp.ofLp ((physicalCoframe H hs hp).symm x) = nativeBack H *ᵥ WithLp.ofLp x := by
  let W := physicalCoframe H hs hp
  have h := physicalCoframe_apply H hs hp (W.symm x)
  change WithLp.ofLp (W (W.symm x)) = _ at h
  rw [W.apply_symm_apply] at h
  calc
    _ = (nativeBack H*nativeRoot H) *ᵥ WithLp.ofLp (W.symm x) := by
      rw [nativeBack,Matrix.nonsing_inv_mul _ (nativeRoot_unit H hs hp),Matrix.one_mulVec]
    _ = _ := by rw [← Matrix.mulVec_mulVec,← h]

theorem physicalCoframe_basis_back (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (i l : I₀) :
    ((physicalCoframe H hs hp).symm (EuclideanSpace.basisFun I₀ ℝ i)) l = nativeBack H l i := by
  have h := congrFun (physicalCoframe_back H hs hp (EuclideanSpace.basisFun I₀ ℝ i)) l
  simpa [EuclideanSpace.basisFun_apply,Matrix.mulVec,dotProduct,PiLp.single_apply] using h

theorem physicalCoframe_observer (W : X₀ ≃L[ℝ] X₀) (z y : X₀) (d : ℝ) :
    W.symm (W z+d • y) = z+d • W.symm y := by
  rw [map_add,map_smul,W.symm_apply_apply]

/-- The complete center-dependent price includes the real determinant
in integrated quantities. Even where a derivative is taken in material
parameters every occurrence of the real coframe stays inside the law. -/
theorem original_whitened_material_jet {Ω P V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : P → Ω → MatC) (hs : ∀ p θ,(H p θ).transpose=H p θ)
    (hp : ∀ p θ,(phaseImaginaryWeight (H p θ)).PosDef)
    (μ : P → Measure Ω) (z : P → X₀) (d J w : P → ℝ) (f : P → Ω → X₀ → X₀ → V) (k : ℕ) (p : P) :
    let W := fun p θ => physicalCoframe (H p θ) (hs p θ) (hp p θ)
    iteratedFDeriv ℝ k (fun p => ∫ θ, (w p*J p) • (∫ y : X₀, f p θ (z p+d p • y) y) ∂(μ p)) p =
      iteratedFDeriv ℝ k (fun p => ∫ θ,
        ((w p*J p)*|(LinearMap.det (W p θ).toLinearEquiv.toLinearMap)⁻¹|) •
          (∫ y : X₀,f p θ (z p+d p • (W p θ).symm y) ((W p θ).symm y)) ∂(μ p)) p :=
  moving_whitened_site_jet μ z d J w _ f k p

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

def sourceCoordinates (W : X₀ ≃L[ℝ] X₀) (q : X₀ → Matrix κ ν ℂ) : X₀ → Matrix κ ν ℂ :=
  fun y => q (W.symm y)

def directionCoordinates (W : X₀ ≃L[ℝ] X₀) (A : MatR) (q : I₀ → X₀ → Matrix κ ν ℂ)
    (i : I₀) (y : X₀) : Matrix κ ν ℂ :=
  directionChange A (fun l => q l (W.symm y)) i

def spatialEntries (q : X₀ → Matrix κ ν ℂ) (z : X₀) (i : I₀) : Matrix κ ν ℂ :=
  fun a j => fderiv ℝ (fun y => q y a j) z (EuclideanSpace.basisFun I₀ ℝ i)

/-- The gradient slots used by the first transport operator are the
actual derivatives of the original carrier along the inverse coframe. -/
theorem spatialEntries_sourceCoordinates (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (q : X₀ → Matrix κ ν ℂ) (z : X₀)
    (reg : ∀ a j, DifferentiableAt ℝ (fun x => q x a j) z) :
    let W := physicalCoframe H hs hp
    spatialEntries (sourceCoordinates W q) (W z) =
      directionChange (nativeBack H).transpose (spatialEntries q z) := by
  intro W
  funext i a j
  let f := fun x => q x a j
  let e := EuclideanSpace.basisFun I₀ ℝ
  let v := W.symm (e i)
  have diff := ((show DifferentiableAt ℝ f (W.symm (W z)) by simpa using reg a j).hasFDerivAt.comp
    (W z) W.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ W.symm) (W z) (e i) = _
  rw [diff,ContinuousLinearMap.comp_apply,W.symm_apply_apply]
  change fderiv ℝ f z v = ∑ l,(nativeBack H l i:ℂ)*fderiv ℝ f z (e l)
  calc
    _ = fderiv ℝ f z (∑ l,v l • e l) := congrArg (fderiv ℝ f z) (e.sum_repr v).symm
    _ = _ := by
      simp only [map_sum,map_smul,Complex.real_smul]
      apply Finset.sum_congr rfl
      intro l _
      rw [show v l=nativeBack H l i from physicalCoframe_basis_back H hs hp i l]

/-- Every Taylor row of each zero-order matrix, including connection,
is a Taylor reading at the original material point. This statement
accepts all ordered derivative directions. -/
theorem sourceCoordinates_jet (W : X₀ ≃L[ℝ] X₀) (q : X₀ → Matrix κ ν ℂ)
    (z : X₀) (a : κ) (j : ν) (k : ℕ) (v : Fin k → X₀) :
    iteratedFDeriv ℝ k (fun y => sourceCoordinates W q y a j) (W z) v =
      iteratedFDeriv ℝ k (fun y => q y a j) z (fun t => W.symm (v t)) := by
  let f := fun x => q x a j
  have h := W.symm.iteratedFDerivWithin_comp_right f (by simp : UniqueDiffOn ℝ (Set.univ : Set X₀))
    (by simp : W.symm (W z) ∈ (Set.univ : Set X₀)) (i := k)
  change iteratedFDeriv ℝ k (f ∘ W.symm) (W z) v = _
  have ev := congrArg (fun A => A v) h
  simp only [preimage_univ, iteratedFDerivWithin_univ,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, W.symm_apply_apply] at ev
  exact ev

theorem sourceCoordinates_taylor (W : X₀ ≃L[ℝ] X₀) (q : X₀ → Matrix κ ν ℂ)
    (z y : X₀) (k : ℕ) (a : κ) (j : ν) :
    eval (fun i => (y i:ℂ)) (entryTaylor (fun x => sourceCoordinates W q x a j) (W z) k) =
      (k.factorial:ℂ)⁻¹*iteratedFDeriv ℝ k (fun x => q x a j) z (fun _ => W.symm y) := by
  rw [entryTaylor_eval,sourceCoordinates_jet]

/-- Contraction of the direction matrix with the untransformed
physical covector components. This is the ordinary chain rule in the
source-variable index, including both real and imaginary coefficient rows. -/
theorem physical_direction_contraction (A : MatR) (q : I₀ → Matrix κ ν ℂ) (f : I₀ → ν → ℂ) (a : κ) :
    (∑ i,(directionChange A q i *ᵥ f i) a) =
      ∑ l,(q l *ᵥ (fun j => ∑ i,(A i l:ℂ)*f i j)) a := by
  simp only [directionChange,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ i,∑ j,∑ l,(A i l:ℂ)*q l a j*f i j) = ∑ i,∑ l,∑ j,(A i l:ℂ)*q l a j*f i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l,∑ i,∑ j,(A i l:ℂ)*q l a j*f i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- At the physical observation the zero-order matrices are precisely
those at z+d W⁻¹Y. The derivative expression is returned to the
original real coordinates, with no change of component frame. -/
theorem whitened_observedStress (W : X₀ ≃L[ℝ] X₀) (A : MatR) (H : MatC)
    (d : ℝ) (z y : X₀) (car conn : X₀ → Matrix κ ν ℂ) (dir : I₀ → X₀ → Matrix κ ν ℂ)
    (f : ν → MvPolynomial I₀ ℂ) (a : κ) :
    let t := d*(Real.sqrt (2*(1:ℝ)))⁻¹
    let x := z+t • W.symm y
    let evalY := eval (fun i => (y i:ℂ))
    let value := fun j => evalY (f j)
    observedStress 1 d H (W z) y (sourceCoordinates W car) (sourceCoordinates W conn)
        (directionCoordinates W A dir) f a =
      Complex.I*(car x *ᵥ value) a+
        (d:ℂ)*(∑ l,(dir l x *ᵥ (fun j => ∑ i,(A i l:ℂ)*evalY (envelopeRow 1 H i (f j)))) a)+
        (d:ℂ)^2*(conn x *ᵥ value) a := by
  dsimp only [observedStress,sourceCoordinates,directionCoordinates]
  rw [physicalCoframe_observer]
  rw [physical_direction_contraction]

end PhysicalCoordinates

section Recursion

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- Pull the finite recursion all the way back to the original
physical observation. The inputs are the unwhitened source matrices
and original interpolation and spectral readings. The elliptic
normalization, first differential, Hermitian Gram, range section and
all coefficient cancellations are obtained on this same column. -/
theorem actual_whitened_transport_factor (S : ℕ) (H : MatC) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (z : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : I₀ → X₀ → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (rL : ∀ a i,conj (L a i)=L a i) (rC : ∀ a j,conj (car z a j)=car z a j)
    (rT : ∀ i a j,conj (spatialEntries car z i a j)=spatialEntries car z i a j)
    (rA : ∀ i a j,conj (dir i z a j)=dir i z a j) :
    let X := (L*symbolColumns (fun i => dir i z) B).transpose
    let F := -(L*symbolColumns (spatialEntries car z) B).transpose
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) X
    let M := Complex.I • car z
    H*X=F → (phaseRowGram X F).PosDef → car z *ᵥ B=0 → M.mulVecLin.range=L.mulVecLin.ker →
    (∀ u ≤ 3*S+n, ∀ v ≤ 3*S+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0) →
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let U := realMatrixC (nativeRoot H)*X
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W conn)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P M L B 1 U S
    vs.length = S+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      polyApply (constMatrix L) (coefficientRow P 1 vs)=0 ∧
      ∀ d b : {r:ℝ // 0<r},∀ w : ℝ,∀ y : X₀,∀ a,
        let f := fun (p : ν → MvPolynomial I₀ ℂ) =>
          let x := z+((d:ℝ)*(Real.sqrt 2)⁻¹) • W.symm y
          let v := fun j => eval (fun i => (y i:ℂ)) (p j)
          Complex.I*(car x *ᵥ v) a+
            (d:ℂ)*(∑ l,(dir l x *ᵥ (fun j => ∑ i,(nativeRoot H i l:ℂ)*
              eval (fun t => (y t:ℂ)) (envelopeRow 1 H' i (p j)))) a)+
            (d:ℂ)^2*(conn x *ᵥ v) a
        let tails := observedTail (d:ℂ) f (fun k p => eval (fun i => (y i:ℂ)) (P k p a))
        (w:ℂ)*waveValue (d:ℂ) f vs=((w:ℂ)*((d:ℂ)/(b:ℂ))^S)*
          ((b:ℂ)^S*(d:ℂ)*tailValue tails 1 vs) := by
  intro X F Z M interp hG null range reserve W H' U P vs
  let car' := sourceCoordinates W car
  let conn' := sourceCoordinates W conn
  let dir' := directionCoordinates W (nativeRoot H) dir
  have carrier : car' (W z)=car z := congrArg car (W.symm_apply_apply z)
  have directions : (fun i => dir' i (W z))=directionChange (nativeRoot H) (fun i => dir i z) := by
    funext i
    simp only [dir',directionCoordinates,W.symm_apply_apply]
  have spatial := spatialEntries_sourceCoordinates H hs hp car z reg
  change spatialEntries car' (W z)=directionChange (nativeBack H).transpose (spatialEntries car z) at spatial
  have Ueq : (L*symbolColumns (fun i => dir' i (W z)) B).transpose=U := by
    rw [directions,projected_directionChange]
  have phase : H'*(L*symbolColumns (fun i => dir' i (W z)) B).transpose =
      -(L*symbolColumns (spatialEntries car' (W z)) B).transpose := by
    rw [spatial,directions]
    exact whitened_projected_interpolation H hs hp _ _ L B interp
  have gramEq : twoColumnGram U=twoColumnGram Z := nativeRoot_gram H hs hp X
  have pos : (twoColumnGram U).PosDef := by
    rw [gramEq,show twoColumnGram Z=phaseRowGram X F from
      sqrtWeightedColumns_gram_eq_phaseRowGram H X F hs interp hp.posSemidef]
    exact hG
  have eqs := nativeRoot_spectrum H hs hp X
  have paid (u : ℕ) (hu : u≤3*S+Fintype.card I₀) (v : ℕ) (hv : v≤3*S+Fintype.card I₀) :
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0 := by
    rw [show gramCross U=gramCross Z from eqs.1,show gramDet U=gramDet Z from eqs.2.1]
    exact reserve u (by simpa using hu) v (by simpa using hv)
  have solve := actual_stress_transport_coefficients S 1 zero_lt_one H' (W z) car' conn' dir' L B rL
    (fun i a j => by
      change conj (spatialEntries car' (W z) i a j) = spatialEntries car' (W z) i a j
      rw [spatial]
      exact directionChange_real (nativeBack H).transpose _ rT i a j)
    (fun i a j => by
      have eq := congrArg (fun d : I₀ → Matrix κ ν ℂ => d i a j) directions
      change conj (dir' i (W z) a j) = dir' i (W z) a j
      rw [eq]
      exact directionChange_real (nativeRoot H) _ rA i a j)
    (fun a j => by rw [carrier]; exact rC a j)
    (whitenedHessian_symm H hs) (whitenedHessian_imaginary H hs hp) phase
    (by rwa [carrier]) (by rwa [carrier]) (by rwa [Ueq]) (by rw [Ueq]; exact paid)
    (complementaryMatrix M) (by rw [carrier]; exact complementaryMatrix_spec M) S le_rfl
  change
    (transportCoefficients P (Complex.I • car' (W z)) L B 1
      (L*symbolColumns (fun i => dir' i (W z)) B).transpose S (complementaryMatrix M)).length=S+1 ∧ _ at solve
  rw [carrier,Ueq] at solve
  refine ⟨solve.1,solve.2.1,solve.2.2.1,solve.2.2.2,?_⟩
  intro d b w y a
  have h := observedStress_factor S 1 d.property b.property w H' (W z) y car' conn' dir' vs
    solve.1 solve.2.2.1 a
  simpa only [car',conn',dir',whitened_observedStress,mul_one] using h

/-- A genuine irrational sample gives all finite shifted denominators
at once, computed on the actual native Gram. This also applies to the
continued marked center at its prescribed quadratic irrational. -/
theorem native_shifted_poles_nonzero (Z : Matrix I₀ (Fin 2) ℂ) (pos : (twoColumnGram Z).PosDef)
    (irr : Irrational (spectralRatio (gramCross Z) (gramDet Z))) (u v : ℕ) :
    ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0 := by
  let p := spectralPlus (gramCross Z) (gramDet Z)
  let q := spectralMinus (gramCross Z) (gramDet Z)
  have neg : q<0 := (signed_gram_eigenvalues Z pos).2.1
  intro eq
  change ((u:ℝ)+1)*p+((v:ℝ)+1)*q=0 at eq
  apply irr
  refine ⟨((v:ℚ)+1)/((u:ℚ)+1),?_⟩
  change ((((v:ℚ)+1)/((u:ℚ)+1):ℚ):ℝ)=p/|q|
  push_cast
  rw [abs_of_neg neg]
  apply (div_eq_div_iff (by positivity) (neg_ne_zero.mpr neg.ne)).mpr
  nlinarith

end Recursion

section NativeComponents

open CriticalEmbedding.Phase1
open scoped InnerProductSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "Cov" => StrongDual ℝ X₀

/-- Keep the physical cotangent trivialization throughout the independent
variable change. In these coordinates B contains the real and imaginary
parts of the very right pair in the original P04 phase graph. -/
def nativeRightColumn (b : Fin 2 → Cov) (i : I₀) : ℂ := (b 0 (e₀ i):ℂ)+(b 1 (e₀ i):ℂ)*Complex.I

private theorem native_real_symbol (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (ξ b : Cov) (q : S) :
    ∑ l, mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ l)) q * b (e₀ l) =
      mixedStressCovector j ξ b q := by
  have eq := congrArg (fun β : Cov => ξ (contractionKernelCovectorOperator j.toLinearMap β q))
    (primaryDerivative_coordinates b)
  simp only [mixedStressCovector_apply, map_sum, map_smul, _root_.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] at eq ⊢
  exact eq.symm

theorem native_complex_symbol (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (ξ : Cov) (b : Fin 2 → Cov) (q : S) :
    (∑ l, (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ l)) q : ℂ)*nativeRightColumn b l) =
      (mixedStressCovector j ξ (b 0) q : ℂ)+(mixedStressCovector j ξ (b 1) q : ℂ)*Complex.I := by
  have h (i : Fin 2) : (∑ l,(mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ l)) q:ℂ)*
      (b i (e₀ l):ℂ))=(mixedStressCovector j ξ (b i) q:ℂ) := by
    exact_mod_cast native_real_symbol j ξ (b i) q
  simp only [nativeRightColumn,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,h]

theorem native_symbol_mul_right (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (rows : X₀ → κ → S)
    (ξ : Cov) (b : Fin 2 → Cov) (x : X₀) (a : κ) :
    (physicalKernelSymbol j rows ξ x *ᵥ nativeRightColumn b) a =
      (mixedStressCovector j ξ (b 0) (rows x a):ℂ)+(mixedStressCovector j ξ (b 1) (rows x a):ℂ)*Complex.I :=
  native_complex_symbol j ξ b _

theorem native_symbol_derivative_mul_right (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (rows : X₀ → κ → S)
    (ξ : Cov) (b : Fin 2 → Cov) (x : X₀) (a : κ) (i : I₀)
    (reg : DifferentiableAt ℝ (fun y => rows y a) x) :
    (spatialEntries (physicalKernelSymbol j rows ξ) x i *ᵥ nativeRightColumn b) a =
      let q := fderiv ℝ (fun y => rows y a) x (e₀ i)
      (mixedStressCovector j ξ (b 0) q : ℂ)+(mixedStressCovector j ξ (b 1) q : ℂ)*Complex.I := by
  let q := fderiv ℝ (fun y => rows y a) x (e₀ i)
  have slot (l : I₀) : spatialEntries (physicalKernelSymbol j rows ξ) x i a l =
      (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ l)) q : ℂ) := by
    let f := Complex.ofRealCLM.comp (mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ l)))
    exact congrArg (fun L : X₀ →L[ℝ] ℂ => L (e₀ i)) (f.hasFDerivAt.comp x reg.hasFDerivAt).fderiv
  change (∑ l,spatialEntries _ _ _ a l * nativeRightColumn b l)=_
  simp_rw [slot]
  exact native_complex_symbol j ξ b q

/-- Coordinates of the genuine left stresses in the central kernel
basis. Only their coordinates are frozen for the projected equation. -/
def actualLeftCoordinates {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : S →L[ℝ] N) (frame : Module.Basis κ ℝ C.ker) (q : Fin 2 → S)
    (hq : ∀ i,q i ∈ C.ker) (i : Fin 2) (a : κ) : ℝ :=
  frame.repr (⟨q i,hq i⟩ : C.ker) a

theorem actualLeftCoordinates_read {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : S →L[ℝ] N) (frame : Module.Basis κ ℝ C.ker) (q : Fin 2 → S) (hq : ∀ i,q i∈C.ker)
    (l : StrongDual ℝ S) (i : Fin 2) :
    ∑ a,actualLeftCoordinates C frame q hq i a * l (frame a:S) = l (q i) := by
  have eq := congrArg (l.comp C.ker.subtypeL) (frame.sum_repr (⟨q i,hq i⟩ : C.ker))
  simpa only [map_sum,map_smul,smul_eq_mul,actualLeftCoordinates,ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply] using eq

private theorem nativeLeft_complex {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    (C : S →L[ℝ] N) (frame : Module.Basis κ ℝ C.ker) (q : Fin 2 → S) (hq : ∀ i,q i∈C.ker)
    (f g : StrongDual ℝ S) (l : Fin 2) :
    (∑ a,(actualLeftCoordinates C frame q hq l a:ℂ)*
      ((f (frame a:S):ℂ)+(g (frame a:S):ℂ)*Complex.I)) =
      (f (q l):ℂ)+(g (q l):ℂ)*Complex.I := by
  let «λ₀» := actualLeftCoordinates C frame q hq
  have m (k : StrongDual ℝ S) :
      ∑ a,(«λ₀» l a:ℂ)*(k (frame a:S):ℂ)=(k (q l):ℂ) := by
    exact_mod_cast actualLeftCoordinates_read C frame q hq k l
  simp only [mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [m,m]

private theorem openedRead (f : Fin 2 → Matrix I₀ (Fin 2) ℝ) (i : I₀) (a : Fin 2) :
    openedRightTable f i a = (f 0 i a:ℂ)+(f 1 i a:ℂ)*Complex.I := by
  simp only [openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul]
  exact (Complex.re_add_im _).symm

/-- Recover both actual P04 tables directly from the physical direction
symbol, the spatial derivative of the carrier, and the chosen left rows.
The negative sign on the second reading follows by differentiating
C(y)q(y)=0. The two output identities compare the complete complex
tables before any Gram matrix or transport equation is formed. -/
theorem native_physical_symbol_tables {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℝ N]
    [FiniteDimensional ℝ N] (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S,v≠0 → 0<metric v v) (C : X₀ → S →L[ℝ] N) (z : X₀)
    (onto : Function.Surjective (C z)) (dc : DifferentiableAt ℝ C z)
    (frame : Module.Basis κ ℝ (C z).ker) (rows : X₀ → κ → S) (base : ∀ a,rows z a=(frame a:S))
    (regular : ∀ a,DifferentiableAt ℝ (fun y => rows y a) z)
    (kern : ∀ a,(fun y => C y (rows y a)) =ᶠ[𝓝 z] fun _ => 0)
    (ξ : Cov) (r : Fin 2 → Cov) (q : Fin 2 → S)
    (null : ∀ i,mixedStressPencil j (C z) ξ (r i)=0) (left : ∀ i,q i ∈ (C z).ker) :
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates (C z) frame q left i a:ℂ)
    let B := nativeRightColumn r
    let T := spatialEntries (physicalKernelSymbol j rows ξ) z
    let «D» := fun i => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ i)) z
    let pair := nativePhysicalPair j metric (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (C z) (fderiv ℝ C z) ξ r q
    (L*symbolColumns «D» B).transpose=pair.1 ∧ -(L*symbolColumns T B).transpose=pair.2 ∧
      physicalKernelSymbol j rows ξ z *ᵥ B=0 := by
  intro L B T «D» pair
  let h := fun k => mixedStressCovector j ξ (r k)
  have kills (k : Fin 2) : ∀ t∈(C z).ker,h k t=0 :=
    (mem_mixedStressPencil_ker_iff _ _ _ _).mp (null k)
  let coef := fun k => metricRowCoefficient metric (C z) (h k)
  have read (a : κ) (k : Fin 2) (i : I₀) :
      -h k (fderiv ℝ (fun y => rows y a) z (e₀ i)) =
      coef k (fderiv ℝ C z (e₀ i) (frame a:S)) := by
    simpa only [base] using metricRowCoefficient_kernel_section_reading C (fun y => rows y a) dc
      (regular a) (kern a) metric positive onto (h k) (kills k) (e₀ i)
  constructor
  · apply Matrix.ext
    intro i l
    let f := fun k => mixedStressCovector j (InnerProductSpace.toDual ℝ X₀ (e₀ i)) (r k)
    change (∑ a,L l a*(physicalKernelSymbol j rows _ z *ᵥ nativeRightColumn r) a) = openedRightTable _ i l
    simp_rw [native_symbol_mul_right,base]
    rw [nativeLeft_complex (C z) frame q left (f 0) (f 1) l,openedRead]
    exact congrArg₂ (fun v w : ℝ => (v:ℂ)+(w:ℂ)*Complex.I)
      (EuclideanSpace.basisFun_inner (𝕜 := ℝ) («ι» := Fin n) (contractionKernelCovectorOperator j.toLinearMap (r 0) (q l)) i)
      (EuclideanSpace.basisFun_inner (𝕜 := ℝ) («ι» := Fin n) (contractionKernelCovectorOperator j.toLinearMap (r 1) (q l)) i)
  constructor
  · apply Matrix.ext
    intro i l
    change -(∑ a,L l a*(spatialEntries (physicalKernelSymbol j rows ξ) z i *ᵥ nativeRightColumn r) a) =
      openedRightTable _ i l
    rw [← Finset.sum_neg_distrib]
    let f := fun k => (coef k).comp (fderiv ℝ C z (e₀ i))
    have slot (a : κ) : -(L l a*(spatialEntries (physicalKernelSymbol j rows ξ) z i *ᵥ nativeRightColumn r) a) =
        L l a*((f 0 (frame a:S):ℂ)+(f 1 (frame a:S):ℂ)*Complex.I) := by
      rw [native_symbol_derivative_mul_right j rows ξ r z a i (regular a)]
      dsimp only
      have eq0 := congrArg Complex.ofReal (read a 0 i)
      have eq1 := congrArg Complex.ofReal (read a 1 i)
      change -(L l a*((h 0 _:ℂ)+(h 1 _:ℂ)*Complex.I)) = _
      change -(L l a*_) = L l a*((coef 0 _:ℂ)+(coef 1 _:ℂ)*Complex.I)
      simp only [Complex.ofReal_neg] at eq0 eq1
      refine Eq.trans ?_ (congrArg₂ (fun p q : ℂ => L l a * (p + q * Complex.I)) eq0 eq1)
      ring
    simp_rw [slot]
    rw [nativeLeft_complex (C z) frame q left (f 0) (f 1) l,openedRead]
    rfl
  · funext a
    rw [native_symbol_mul_right,base,show mixedStressCovector j ξ (r 0) (frame a:S)=0 from
      kills 0 _ (frame a).property,show mixedStressCovector j ξ (r 1) (frame a:S)=0 from kills 1 _ (frame a).property]
    simp

end NativeComponents

section MaterialCarrier

/-- Quadratic part of the actual primary exponential. -/
def coframeQuadratic (H : MatC) (v : I₀ → ℂ) : ℂ := v ⬝ᵥ (H *ᵥ v)

theorem coframeQuadratic_eq_sum (H : MatC) (x : X₀) :
    coframeQuadratic H (fun i => (x i:ℂ)) = ∑ i,∑ j,H i j*(x i:ℂ)*(x j:ℂ) := by
  simp only [coframeQuadratic,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coframeQuadratic_congruence (H Q : MatC) (v : I₀ → ℂ) :
    coframeQuadratic (Q.transpose*H*Q) v = coframeQuadratic H (Q *ᵥ v) := by
  change v ⬝ᵥ ((Q.transpose*H*Q) *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v))
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

theorem coframe_cast_back (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (x : X₀) :
    realMatrixC (nativeBack H) *ᵥ (fun i => (x i:ℂ)) =
      (fun i => ((physicalCoframe H hs hp).symm x i:ℂ)) := by
  funext i
  have eq := congrFun (physicalCoframe_back H hs hp x) i
  change ∑ j,(nativeBack H i j:ℂ)*(x j:ℂ)=_
  exact_mod_cast eq.symm

/-- The linear covector in the scalar phase is pushed by the dual
inverse. The component seed of the wave itself is still B. The two
uses of a covector are therefore compatible at every physical site. -/
theorem primaryCarrier_whitened (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ) :
    let W := physicalCoframe H hs hp
    primaryCarrier (whitenedHessian H) (ξ.comp W.symm.toContinuousLinearMap) (W z) d (W x) =
      primaryCarrier H ξ z d x := by
  intro W
  have linear : ξ.comp W.symm.toContinuousLinearMap (W x-W z) = ξ (x-z) := by
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,map_sub,W.symm_apply_apply]
  have offset : W.symm (primaryOffset (W z) d (W x))=primaryOffset z d x := by
    simp only [primaryOffset,map_smul,map_sub,W.symm_apply_apply]
  have quadratic := coframeQuadratic_congruence H (realMatrixC (nativeBack H))
    (fun i => (primaryOffset (W z) d (W x) i:ℂ))
  rw [coframe_cast_back H hs hp,show (fun i => ((physicalCoframe H hs hp).symm
      (primaryOffset (W z) d (W x)) i:ℂ))=(fun i => (primaryOffset z d x i:ℂ)) from
      congrArg (fun v : X₀ => fun i => (v i:ℂ)) offset] at quadratic
  simp only [primaryCarrier_eq_exp,linear,← coframeQuadratic_eq_sum]
  rw [show coframeQuadratic (whitenedHessian H) (fun i => (primaryOffset (W z) d (W x) i:ℂ))=
    coframeQuadratic H (fun i => (primaryOffset z d x i:ℂ)) from quadratic]

/-- Joint differentiation in the marked parameters of the identity of
physical exponentials retains all dependence of W and its inverse.
It applies to mixed center/angle/width/observer parameters in one product. -/
theorem primaryCarrier_whitened_jet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P → MatC) (hs : ∀ p,(H p).transpose=H p) (hp : ∀ p,(phaseImaginaryWeight (H p)).PosDef)
    (ξ : P → StrongDual ℝ X₀) (z x : P → X₀) (d : P → ℝ) (k : ℕ) (p : P) :
    let W := fun p => physicalCoframe (H p) (hs p) (hp p)
    iteratedFDeriv ℝ k (fun p => primaryCarrier (whitenedHessian (H p)) ((ξ p).comp (W p).symm.toContinuousLinearMap)
      (W p (z p)) (d p) (W p (x p))) p =
      iteratedFDeriv ℝ k (fun p => primaryCarrier (H p) (ξ p) (z p) (d p) (x p)) p := by
  intro W
  apply congrArg (fun f : P → ℂ => iteratedFDeriv ℝ k f p)
  funext p
  exact primaryCarrier_whitened (H p) (hs p) (hp p) (ξ p) (z p) (x p) (d p)

end MaterialCarrier

section MarkedTransport

open CriticalEmbedding.Phase1

variable {k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "V₀" => E (criticalDim n)

/-- Continue the chosen central kernel basis by the original right
inverse. All sections stay in the true moving kernel, and recover the
elected basis at the center. No extension of a different frame is used. -/
def materialKernelRows (z : X₀) (frame : Module.Basis κ ℝ («D».row z).ker) (x : X₀) (a : κ) : S :=
  «D».kernelPart x (frame a:S)

theorem materialKernelRows_spec (z : X₀) (hz : z∈«D».domain) (frame : Module.Basis κ ℝ («D».row z).ker) :
    (∀ a,materialKernelRows «D» z frame z a=(frame a:S)) ∧
    (∀ a,ContDiffOn ℝ ∞ (fun x => materialKernelRows «D» z frame x a) «D».domain) ∧
    (∀ a,(fun y => «D».row y (materialKernelRows «D» z frame y a))=ᶠ[𝓝 z] fun _ => 0) := by
  have inverse : ContDiffOn ℝ ∞ (fun y => metricRowRightInverse («D».metric y) («D».row y)) «D».domain :=
    (contMDiffOn_metricRowRightInverse «D».metric «D».row «D».metricSmooth.contMDiffOn «D».rowSmooth.contMDiffOn
      «D».positive «D».onto).contDiffOn
  refine ⟨fun a => ?_,fun a => ?_,fun a => ?_⟩
  · have eq : «D».row z (frame a:S)=0 := (frame a).property
    simp [materialKernelRows,NormalMeanChart.kernelPart,eq]
  · exact contDiffOn_const.sub (inverse.clm_apply («D».rowSmooth.clm_apply contDiffOn_const))
  · filter_upwards [«D».openDomain.mem_nhds hz] with y hy
    exact «D».kernelPart_mem hy _

/-- A selected ordinary P04 Gaussian sample acts on the original normal
chart with its own right pair, left stresses, source covector and H.
The actual finite coefficient family needs the exact cokernel dimension
of the measured zeroth matrix and the nonresonance of its paid angular
sample. Its interpolation, Gaussian normalization and all positive-order
coefficient equations are built here. -/
theorem marked_whitened_transport (order : ℕ) (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : MatC)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (frame : Module.Basis κ ℝ («D».row z).ker) :
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let rows := materialKernelRows «D» z frame
    let B := nativeRightColumn b
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame l (fun i => (sample.2.1 i).1) i a:ℂ)
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress (F ∘ (e.symm : X₀ → M)) rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let Hsym := sample.2.2.1
    let Hpos := sample.2.2.2.2.1
    let W := physicalCoframe H Hsym Hpos
    let U := realMatrixC (nativeRoot H)*pair.1
    let mat := Complex.I • car z
    mat.mulVecLin.range=L.mulVecLin.ker →
    Irrational (nativePhysicalRatio «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H) →
    let P := stressOperators 1 (whitenedHessian H) (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P mat L B 1 U order
    vs.length=order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      polyApply (constMatrix L) (coefficientRow P 1 vs)=0 := by
  intro pair rows B L car con dir Hsym Hpos W U mat range irr P vs
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz frame
  have reg a := (sm a).contDiffAt («D».openDomain.mem_nhds hz) |>.differentiableAt (by simp)
  have tables := native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z
    («D».onto z hz) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
    frame rows base reg within ξ b l sample.1 (fun i => (sample.2.1 i).1)
  have du : (L*symbolColumns (fun i => dir i z) B).transpose=pair.1 := tables.1
  have dt : -(L*symbolColumns (spatialEntries car z) B).transpose=pair.2 := tables.2.1
  have hF : H*pair.1=pair.2 := sample.2.2.2.1
  have hG : (phaseRowGram pair.1 pair.2).PosDef := sample.2.2.2.2.2.2.1
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
  have posZ : (twoColumnGram Z).PosDef := by
    rw [show twoColumnGram Z=phaseRowGram pair.1 pair.2 from sqrtWeightedColumns_gram_eq_phaseRowGram H _ _
      Hsym hF Hpos.posSemidef]
    exact hG
  have spatial (i : I₀) (a : κ) (v : I₀) : conj (spatialEntries car z i a v)=spatialEntries car z i a v :=
    physicalKernelSymbol_fderiv_real «D».stress rows ξ z _ a v
      ((mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ X₀ (e₀ v))).differentiableAt.comp z (reg a))
  have solve := actual_whitened_transport_factor order H Hsym Hpos z car con dir L B
    (fun a v => ((Complex.ofRealCLM.comp (mixedStressCovector «D».stress ξ
      (InnerProductSpace.toDual ℝ X₀ (e₀ v)))).differentiableAt.comp z (reg a)))
    (fun _ _ => Complex.conj_ofReal _) (fun _ _ => Complex.conj_ofReal _) spatial
    (fun _ _ _ => Complex.conj_ofReal _)
    (by rw [du,dt]; exact hF) (by rw [du,dt]; exact hG) tables.2.2 range
    (by rw [du]; intro u _ v _; exact native_shifted_poles_nonzero Z posZ irr u v)
  rw [du] at solve
  exact ⟨solve.1,solve.2.1,solve.2.2.1,solve.2.2.2.1⟩

end MarkedTransport

section PhysicalWave

open CriticalEmbedding.Phase1
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {κ : Type*} [Fintype κ]
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "PolyCol" => I₀ → MvPolynomial I₀ ℂ

theorem nativeRightColumn_parts (b : Fin 2 → StrongDual ℝ X₀) (i : I₀) :
    (nativeRightColumn b i).re=b 0 (e₀ i) ∧ (nativeRightColumn b i).im=b 1 (e₀ i) := by
  simp [nativeRightColumn,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

/-- The last element of the list is grade zero. Every later step keeps
the original, physically elected two quadratures. -/
theorem whitened_seed_retained {α : Type*} [Fintype α] (P : ℕ → PolyCol → α → MvPolynomial I₀ ℂ)
    (M : Matrix α I₀ ℂ) (L : Matrix (Fin 2) α ℂ) (b : Fin 2 → StrongDual ℝ X₀)
    (U : Matrix I₀ (Fin 2) ℂ) (S : ℕ) (R : Matrix I₀ α ℂ) :
    ∃ rest : List PolyCol, transportCoefficients P M L (nativeRightColumn b) 1 U S R =
      rest ++ [fun i => C (nativeRightColumn b i)] := by
  induction S with
  | zero =>
    have h : rankOne (nativeRightColumn b) (1 : MvPolynomial I₀ ℂ) =
        (fun i => C (nativeRightColumn b i)) := by
      funext i
      exact mul_one _
    exact ⟨[], congrArg (fun w : PolyCol => [w]) h⟩
  | succ S ih =>
    obtain ⟨rest,eq⟩ := ih
    exact ⟨transportStep P M L (nativeRightColumn b) 1 U (transportCoefficients P M L (nativeRightColumn b) 1 U S R) R::rest,
      congrArg (List.cons _) eq⟩

theorem native_forward_basis (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (i j : I₀) : physicalCoframe H hs hp (e₀ i) j=nativeRoot H j i := by
  have h := congrFun (physicalCoframe_apply H hs hp (e₀ i)) j
  simpa [EuclideanSpace.basisFun_apply,Matrix.mulVec,dotProduct,PiLp.single_apply] using h

/-- Apply the genuine Levi-Civita stress to components read in the
whitened independent variable. The remaining matrix in front of their
values is exactly the original connection, evaluated at x. -/
theorem real_coframe_covector_stress (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n))
    (rows : X₀ → κ → S) (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (f : X₀ → I₀ → ℂ) (x : X₀) (a : κ)
    (regular : ∀ i,DifferentiableAt ℝ (fun y => f y i) (physicalCoframe H hs hp x)) :
    let W := physicalCoframe H hs hp
    let dir := fun l => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ l)) x
    complexCovectorStress j G (fun y => f (W y)) x (rows x a) =
      (physicalConnectionMatrix j G rows x *ᵥ f (W x)) a+
        ∑ t,(directionChange (nativeRoot H) dir t *ᵥ
          (fun i => fderiv ℝ (fun y => f y i) (W x) (e₀ t))) a := by
  intro W dir
  have dif (i : I₀) : HasFDerivAt (fun y => f (W y) i)
      ((fderiv ℝ (fun y => f y i) (W x)).comp W.toContinuousLinearMap) x :=
    (regular i).hasFDerivAt.comp x W.toContinuousLinearMap.hasFDerivAt
  have allRows (i l : I₀) : fderiv ℝ (fun y => f (W y) i) x (e₀ l) =
      ∑ t,(nativeRoot H t l:ℂ)*fderiv ℝ (fun y => f y i) (W x) (e₀ t) := by
    rw [(dif i).fderiv,ContinuousLinearMap.comp_apply]
    let A := fderiv ℝ (fun y => f y i) (W x)
    change A (W (e₀ l))=_
    calc
      _ = A (∑ t,W (e₀ l) t • e₀ t) := congrArg A ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W (e₀ l))).symm
      _ = _ := by simp only [map_sum, map_smul, Complex.real_smul, A, W, native_forward_basis]
  rw [complexCovectorStress_matrix j G rows (fun y => f (W y)) x (fun i => (dif i).differentiableAt) a,
    physical_direction_contraction]
  simp_rw [allRows]
  rfl

/-- Both the phase and all spatial derivatives belong to the actual
finite primary. The polynomial rows are evaluated at the new real
coordinates of the same physical observation x. The two waveValue
expressions use precisely the same ordered coefficient list. -/
theorem finite_whitened_covector_stress (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n))
    (rows : X₀ → κ → S) (H : MatC) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ) (hd : 0<d) (vs : List PolyCol) (a : κ) :
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let Y := primaryNormalized 1 (W z) d (W x)
    let phase := primaryCarrier H ξ z d x
    let dir := fun l => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ l)) x
    complexCovectorStress j G (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)) x (rows x a) =
      (physicalConnectionMatrix j G rows x *ᵥ (fun i => (d:ℂ)^4*phase*waveValue (d:ℂ)
        (fun p : PolyCol => eval (fun t => (Y t:ℂ)) (p i)) vs)) a+
      ∑ t,(directionChange (nativeRoot H) dir t *ᵥ (fun i =>
        (d:ℂ)^2*phase*waveValue (d:ℂ) (fun p : PolyCol =>
          Complex.I*(ξ' (e₀ t):ℂ)*eval (fun l => (Y l:ℂ)) (p i)+
            (d:ℂ)*eval (fun l => (Y l:ℂ)) (envelopeRow 1 H' t (p i))) vs)) a := by
  intro W H' ξ' Y phase dir
  rw [real_coframe_covector_stress j G rows H hs hp _ x a (fun i =>
    (finitePrimaryCovector_smooth_component 1 H' ξ' (W z) d vs i).differentiable (by simp) (W x))]
  have ph : primaryCarrier H' ξ' (W z) d (W x) = phase := primaryCarrier_whitened H hs hp ξ z x d
  apply congrArg₂ (· + ·)
  · apply congrArg (fun w : I₀ → ℂ => (physicalConnectionMatrix j G rows x *ᵥ w) a)
    funext i
    have eq := finitePrimaryCovector_apply 1 H' ξ' (W z) d vs (W x) i
    rw [ph] at eq
    exact eq
  · apply Finset.sum_congr rfl
    intro t _
    apply congrArg (fun w : I₀ → ℂ => (directionChange (nativeRoot H) dir t *ᵥ w) a)
    funext i
    have eq := finitePrimaryCovector_fderiv_basis 1 H' ξ' (W z) d vs zero_lt_one hd
      (whitenedHessian_symm H hs) (W x) i t
    rw [ph] at eq
    exact eq

end PhysicalWave
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end

/-! ## The exact ordinary cokernel on the elected physical row -/

noncomputable section
open Set Filter MeasureTheory Matrix Manifold Bundle MvPolynomial
open scoped BigOperators Classical ContDiff Topology Matrix ComplexOrder MatrixOrder ComplexConjugate
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper

section RealAndComplex

variable {α β γ : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- Taking real and imaginary parts of the application of a scalar-
extended real matrix reads its two original real systems. -/
theorem ofRealMatrix_parts (A : Matrix β α ℝ) (v : α → ℂ) :
    (fun i => ((A.map Complex.ofRealHom *ᵥ v) i).re) = A *ᵥ (fun i => (v i).re) ∧
    (fun i => ((A.map Complex.ofRealHom *ᵥ v) i).im) = A *ᵥ (fun i => (v i).im) := by
  have sum_re (f : α → ℂ) : (∑ j, f j).re = ∑ j, (f j).re :=
    map_sum Complex.reCLM f Finset.univ
  have sum_im (f : α → ℂ) : (∑ j, f j).im = ∑ j, (f j).im :=
    map_sum Complex.imCLM f Finset.univ
  constructor <;> funext i <;>
    simp [Matrix.mulVec,dotProduct,sum_re,sum_im,Complex.mul_re,Complex.mul_im]

/-- Full complex row range of a real matrix implies full real row
range. Only the real part of a lift of the real right-hand side is used. -/
theorem real_matrix_onto_of_complex (A : Matrix β α ℝ)
    (onto : Function.Surjective (A.map Complex.ofRealHom).mulVec) :
    Function.Surjective A.mulVec := by
  intro v
  obtain ⟨u,hu⟩ := onto (fun i => (v i:ℂ))
  refine ⟨fun i => (u i).re,?_⟩
  rw [← (ofRealMatrix_parts A u).1,hu]
  funext i
  exact Complex.ofReal_re _

/-- Restore the two independent real preimages, followed by the
actual factor i of the dephased symbol. No complex complement or
normal row is provided to this scalar extension. -/
theorem imaginary_matrix_image_of_real_exact (A : Matrix β α ℝ) (L : Matrix γ β ℝ)
    (exactReal : A.mulVecLin.range=L.mulVecLin.ker) :
    (Complex.I • A.map Complex.ofRealHom).mulVecLin.range=(L.map Complex.ofRealHom).mulVecLin.ker := by
  let Ac := A.map Complex.ofRealHom
  let Lc := L.map Complex.ofRealHom
  have kill (v : α → ℝ) : L *ᵥ (A *ᵥ v)=0 := by
    have mem : A *ᵥ v ∈ A.mulVecLin.range := ⟨v,rfl⟩
    rw [exactReal] at mem
    exact mem
  have exactC : Ac.mulVecLin.range=Lc.mulVecLin.ker := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      change Lc *ᵥ (Ac *ᵥ u)=0
      have ⟨lr,li⟩ := ofRealMatrix_parts L (Ac *ᵥ u)
      have ⟨ar,ai⟩ := ofRealMatrix_parts A u
      change (fun i => ((Lc *ᵥ (Ac *ᵥ u)) i).re)=_ at lr
      change (fun i => ((Lc *ᵥ (Ac *ᵥ u)) i).im)=_ at li
      rw [ar,kill] at lr
      rw [ai,kill] at li
      exact funext fun i => Complex.ext (congrFun lr i) (congrFun li i)
    · intro hv
      change Lc *ᵥ v=0 at hv
      have ⟨vr,vi⟩ := ofRealMatrix_parts L v
      have realMem : (fun i => (v i).re) ∈ L.mulVecLin.ker := by
        change L *ᵥ _=0
        rw [← vr,hv]
        rfl
      have imagMem : (fun i => (v i).im) ∈ L.mulVecLin.ker := by
        change L *ᵥ _=0
        rw [← vi,hv]
        rfl
      rw [← exactReal] at realMem imagMem
      obtain ⟨p,hp⟩ := realMem
      obtain ⟨q,hq⟩ := imagMem
      let u := fun i => (⟨p i,q i⟩:ℂ)
      refine ⟨u,?_⟩
      have ⟨ur,ui⟩ := ofRealMatrix_parts A u
      funext i
      apply Complex.ext
      · exact (congrFun ur i).trans (congrFun hp i)
      · exact (congrFun ui i).trans (congrFun hq i)
  change (Complex.I • Ac).mulVecLin.range=Lc.mulVecLin.ker
  rw [← exactC]
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨Complex.I • x,by change Ac *ᵥ (_ • _) = (_ • Ac) *ᵥ _; rw [Matrix.mulVec_smul,Matrix.smul_mulVec]⟩
  · rintro ⟨x,rfl⟩
    refine ⟨Complex.I⁻¹ • x,?_⟩
    change (Complex.I • Ac) *ᵥ (Complex.I⁻¹ • x)=Ac *ᵥ x
    rw [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ Complex.I_ne_zero,one_smul]

/-- Positive Gram on a projected pair forces the original two real left
rows to have full rank. Both the real whitening and the position table
factor through the displayed two rows. -/
theorem ordinary_left_onto_of_projected_gram {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    (L : Matrix (Fin 2) β ℝ) (A : Matrix β «ι» ℂ) (W : Matrix «ι» «ι» ℂ)
    (positive : (twoColumnGram (W*((L.map Complex.ofRealHom)*A).transpose)).PosDef) :
    Function.Surjective L.mulVec := by
  let Lc := L.map Complex.ofRealHom
  let X := (Lc*A).transpose
  let U := W*X
  have gram : (twoColumnGram U).rank=2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero positive.det_pos.ne'
  have low : 2≤Lc.rank := calc
    2 = (twoColumnGram U).rank := gram.symm
    _ ≤ U.rank := Matrix.rank_mul_le_right U.conjTranspose U
    _ ≤ X.rank := Matrix.rank_mul_le_right W X
    _ = (Lc*A).rank := Matrix.rank_transpose _
    _ ≤ Lc.rank := Matrix.rank_mul_le_left Lc A
  exact real_matrix_onto_of_complex L (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm Lc.rank_le_card_height (by simpa using low)))

end RealAndComplex

section ActualRealRows

variable {n k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- Covectors in the basis used to write the source and target rows.
Evaluation is an equivalence on the full real spaces, also when the
index family is empty. -/
def nativeDualEvaluation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (e : Module.Basis κ ℝ V) : StrongDual ℝ V ≃ₗ[ℝ] (κ → ℝ) where
  toFun f i := f (e i)
  invFun u := (e.constr ℝ u).toContinuousLinearMap
  left_inv f := by
    ext v
    change e.constr ℝ (fun i => f (e i)) v=f v
    exact congrArg (fun l : V →ₗ[ℝ] ℝ => l v) (e.ext (fun i => e.constr_basis _ _ _))
  right_inv u := funext fun i => e.constr_basis _ _ _
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeRealCarrier (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (C : S →L[ℝ] E k) (ξ : StrongDual ℝ X₀)
    (frame : Module.Basis κ ℝ C.ker) : Matrix κ I₀ ℝ :=
  fun a i => mixedStressCovector j ξ (InnerProductSpace.toDual ℝ X₀ (e₀ i)) (frame a:S)

/-- Real rank of the measured carrier follows from the original
ordinary pencil rather than the invertibility of a separately
postulated coordinate matrix. -/
theorem nativeRealCarrier_rank (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (C : S →L[ℝ] E k) (ξ : StrongDual ℝ X₀)
    (frame : Module.Basis κ ℝ C.ker) (corank : Module.finrank ℝ (mixedStressPencil j C ξ).ker=2) :
    (nativeRealCarrier j C ξ frame).rank+2=n := by
  let P := mixedStressPencil j C ξ
  let d := nativeDualEvaluation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let t := nativeDualEvaluation frame
  let A := nativeRealCarrier j C ξ frame
  have measure (b : StrongDual ℝ X₀) : A *ᵥ d b = t (P b) :=
    funext fun a => native_real_symbol j ξ b (frame a:S)
  have ran : A.mulVecLin.range=P.range.map t.toLinearMap := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨P (d.symm w),⟨d.symm w,rfl⟩,?_⟩
      have measured := (measure (d.symm w)).symm
      rw [d.apply_symm_apply] at measured
      exact measured
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨d b,measure b⟩
  have rank : A.rank=Module.finrank ℝ P.range := by
    change Module.finrank ℝ A.mulVecLin.range = _
    rw [ran,LinearEquiv.finrank_map_eq]
  have dim : Module.finrank ℝ (StrongDual ℝ X₀)=n := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using d.finrank_eq
  have sum := P.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ P.range+Module.finrank ℝ P.ker=Module.finrank ℝ (StrongDual ℝ X₀) at sum
  rw [rank]
  simpa only [show Module.finrank ℝ P.ker=2 from corank,dim] using sum

/-- Every true left stress annihilates every real input column, not
only the already elected right null vector. -/
theorem nativeRealCarrier_left (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (C : S →L[ℝ] E k)
    (ξ : StrongDual ℝ X₀) (frame : Module.Basis κ ℝ C.ker) (q : Fin 2 → S)
    (hq : ∀ i,q i∈C.ker) (ann : ∀ i b,mixedStressCovector j ξ b (q i)=0) :
    (nativeRealCarrier j C ξ frame).mulVecLin.range ≤ (Matrix.mulVecLin (actualLeftCoordinates C frame q hq)).ker := by
  rintro _ ⟨w,rfl⟩
  let d := nativeDualEvaluation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let b := d.symm w
  have dr : d b=w := d.apply_symm_apply w
  have row a : (nativeRealCarrier j C ξ frame *ᵥ w) a=mixedStressCovector j ξ b (frame a:S) := by
    rw [← dr]
    exact native_real_symbol j ξ b _
  change actualLeftCoordinates C frame q hq *ᵥ (nativeRealCarrier j C ξ frame *ᵥ w)=0
  funext i
  change (∑ a,actualLeftCoordinates C frame q hq i a * _)=0
  simp_rw [row]
  exact (actualLeftCoordinates_read C frame q hq (mixedStressCovector j ξ b) i).trans (ann i b)

end ActualRealRows

section OrdinaryCokernel

variable {n k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- On the ordinary layer, the actual complex range is the exact kernel
of the two selected stresses written in the real central kernel basis.
Positive Gram gives full left rank without passing in an independent
left basis. The rank of the real carrier uses only the corank of the
original geometric pencil. -/
theorem marked_ordinary_cokernel (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : Matrix I₀ I₀ ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (frame : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2) :
    let rows := materialKernelRows «D» z frame
    let car := physicalKernelSymbol «D».stress rows ξ
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame l (fun i => (sample.2.1 i).1) i a:ℂ)
    (Complex.I • car z).mulVecLin.range=L.mulVecLin.ker := by
  intro rows car L
  let left := fun i => (sample.2.1 i).1
  let Lr : Matrix (Fin 2) κ ℝ := actualLeftCoordinates («D».row z) frame l left
  let A := nativeRealCarrier «D».stress («D».row z) ξ frame
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz frame
  have ac : A.map Complex.ofRealHom=car z := by
    ext a i
    change (mixedStressCovector «D».stress ξ _ (frame a:S):ℂ)=
      (mixedStressCovector «D».stress ξ _ (materialKernelRows «D» z frame z a):ℂ)
    rw [base]
  have sub : A.mulVecLin.range≤Lr.mulVecLin.ker :=
    nativeRealCarrier_left «D».stress («D».row z) ξ frame l left fun i => (sample.2.1 i).2
  let B := nativeRightColumn b
  let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i)) z
  let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
  have du : ((Lr.map Complex.ofRealHom)*symbolColumns dir B).transpose=pair.1 :=
    (native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z («D».onto z hz)
      ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)) frame rows base
      (fun a => ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp))
      within ξ b l sample.1 left).1
  have hs : H.transpose=H := sample.2.2.1
  have hp : (phaseImaginaryWeight H).PosDef := sample.2.2.2.2.1
  have interp : H*pair.1=pair.2 := sample.2.2.2.1
  have pos : (phaseRowGram pair.1 pair.2).PosDef := sample.2.2.2.2.2.2.1
  have onto : Function.Surjective Lr.mulVec := by
    apply ordinary_left_onto_of_projected_gram Lr (symbolColumns dir B) (realMatrixC (nativeRoot H))
    rwa [du,nativeRoot_gram H hs hp,sqrtWeightedColumns_gram_eq_phaseRowGram H _ _ hs interp hp.posSemidef]
  have leftDim : Module.finrank ℝ Lr.mulVecLin.range=2 := by
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_pi,Fintype.card_fin]
  have card : Fintype.card κ=n := (Module.finrank_eq_card_basis frame).symm.trans dim
  have rankA : Module.finrank ℝ A.mulVecLin.range+2=n := nativeRealCarrier_rank «D».stress («D».row z) ξ frame ordinary
  have rankL := Lr.mulVecLin.finrank_range_add_finrank_ker
  rw [leftDim,Module.finrank_pi,card] at rankL
  have exactReal := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  have complexImage := imaginary_matrix_image_of_real_exact A Lr exactReal
  rw [ac] at complexImage
  exact complexImage

/-- The usual dimension balance follows directly from the onto normal
row and the dimension of its material stress space. -/
theorem normalChart_cokernel_dimension (z : X₀) (hz : z∈«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n) :
    Module.finrank ℝ («D».row z).ker=n := by
  have rk := («D».row z).toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ («D».row z).range+Module.finrank ℝ («D».row z).ker=Module.finrank ℝ S at rk
  rw [show («D».row z).range=⊤ from LinearMap.range_eq_top.mpr («D».onto z hz),finrank_top] at rk
  omega

/-- An ordinary native source pays the complete complementary solve
on every finite order of the physical transport. The matrix section
appearing inside the list is the existing section of its true range. -/
theorem ordinary_marked_whitened_transport (order : ℕ) (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : Matrix I₀ I₀ ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (frame : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2)
    (irr : Irrational (nativePhysicalRatio «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      («D».row z) (fderiv ℝ «D».row z) ξ b l H)) :
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let rows := materialKernelRows «D» z frame
    let B := nativeRightColumn b
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame l (fun i => (sample.2.1 i).1) i a:ℂ)
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress (F ∘ (e.symm : X₀ → M)) rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let W := physicalCoframe H sample.2.2.1 sample.2.2.2.2.1
    let P := stressOperators 1 (whitenedHessian H) (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P (Complex.I • car z) L B 1 (realMatrixC (nativeRoot H)*pair.1) order
    vs.length=order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      polyApply (constMatrix L) (coefficientRow P 1 vs)=0 :=
  marked_whitened_transport «D» order z hz ξ b l H sample frame
    (marked_ordinary_cokernel «D» z hz ξ b l H sample frame dim ordinary) irr

end OrdinaryCokernel

section FullTrace

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {κ : Type*} [Fintype κ]
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ
local notation "PolyCol" => I₀ → MvPolynomial I₀ ℂ

/-- Contracting the new scalar-phase components against the new
direction-symbol components recovers the original phase covector
on each original basis vector. -/
theorem native_linear_phase_slot (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀) (l : I₀) :
    let W := physicalCoframe H hs hp
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    ∑ t,(nativeRoot H t l:ℂ)*(ξ' (e₀ t):ℂ) = (ξ (e₀ l):ℂ) := by
  intro W ξ'
  have coord (t : I₀) : (EuclideanSpace.basisFun (Fin n) ℝ).repr (W (e₀ l)) t =
      nativeRoot H t l := native_forward_basis H hs hp l t
  have expand := congrArg ξ' ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (W (e₀ l)))
  have last : ξ' (W (e₀ l)) = ξ (e₀ l) := congrArg ξ (W.symm_apply_apply _)
  have real : ∑ t,nativeRoot H t l*ξ' (e₀ t)=ξ (e₀ l) := by
    simpa only [map_sum,map_smul,smul_eq_mul,coord] using expand.trans last
  exact_mod_cast real

private theorem coframe_density_slot (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X₀) (l : I₀)
    (d phase v : ℂ) (u : I₀ → ℂ) :
    let W := physicalCoframe H hs hp
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    (∑ t,(nativeRoot H t l:ℂ)*(d^2*phase*(Complex.I*(ξ' (e₀ t):ℂ)*v+d*u t))) =
      d^2*phase*(Complex.I*(ξ (e₀ l):ℂ)*v+d*(∑ t,(nativeRoot H t l:ℂ)*u t)) := by
  intro W ξ'
  let a := fun t => (nativeRoot H t l:ℂ)
  let b := fun t => (ξ' (e₀ t):ℂ)
  calc
    _ = (d^2*phase*Complex.I*v)*(∑ t,a t*b t)+(d^2*phase*d)*(∑ t,a t*u t) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      change a t*(d^2*phase*(Complex.I*b t*v+d*u t))=_
      ring
    _ = _ := by rw [show (∑ t,a t*b t)=(ξ (e₀ l):ℂ) from native_linear_phase_slot H hs hp ξ l]; ring

/-- The actual physical stress of the pulled-back finite covector equals
the transformed stress operator at the real coordinates of that same
observer. The independent-variable coframe is used on direction rows
without introducing a new physical connection. -/
theorem finite_whitened_original_trace (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n))
    (rows : X₀ → κ → S) (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d : ℝ) (hd : 0<d) (vs : List PolyCol) (a : κ) :
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let Y := primaryNormalized 1 (W z) d (W x)
    let car := physicalKernelSymbol j rows ξ
    let conn := physicalConnectionMatrix j G rows
    let dir := fun i => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let read := fun f => observedStress 1 d H' (W z) Y (sourceCoordinates W car) (sourceCoordinates W conn)
      (directionCoordinates W (nativeRoot H) dir) f a
    complexCovectorStress j G (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)) x (rows x a) =
      (d:ℂ)^2*primaryCarrier H ξ z d x*waveValue (d:ℂ) read vs := by
  intro W H' ξ' Y car conn dir read
  let dC := (d:ℂ)
  let phase := primaryCarrier H ξ z d x
  let «D» := fun i => dir i x
  let v := fun i => waveValue dC (fun f : PolyCol => eval (fun t => (Y t:ℂ)) (f i)) vs
  let u := fun t i => waveValue dC (fun f : PolyCol => eval (fun l => (Y l:ℂ)) (envelopeRow 1 H' t (f i))) vs
  let orig := fun l i => ∑ t,(nativeRoot H t l:ℂ)*u t i
  have algebra := physical_stress_algebra j G rows ξ x a dC phase v orig
  have observer : primaryObserver 1 (W z) d Y=W x := primaryObserver_normalized 1 (W z) d zero_lt_one hd (W x)
  have measured := observedStress_waveValue 1 d H' (W z) Y (sourceCoordinates W car) (sourceCoordinates W conn)
    (directionCoordinates W (nativeRoot H) dir) vs a
  simp only [observer,sourceCoordinates,directionCoordinates,W.symm_apply_apply] at measured
  have inRows : (∑ t,(directionChange (nativeRoot H) «D» t *ᵥ
      (fun i => dC^2*phase*(Complex.I*(ξ' (e₀ t):ℂ)*v i+dC*u t i))) a) =
      ∑ l,(«D» l *ᵥ (fun i => dC^2*phase*(Complex.I*(ξ (e₀ l):ℂ)*v i+dC*orig l i))) a := by
    let g : I₀ → I₀ → ℂ := fun t i => dC^2*phase*(Complex.I*(ξ' (e₀ t):ℂ)*v i+dC*u t i)
    calc
      _ = ∑ l,(«D» l *ᵥ (fun i => ∑ t,(nativeRoot H t l:ℂ)*g t i)) a :=
        physical_direction_contraction (nativeRoot H) «D» g a
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        apply congrArg (fun w : I₀ → ℂ => («D» l *ᵥ w) a)
        funext i
        exact coframe_density_slot H hs hp ξ l dC phase (v i) (fun t => u t i)
  have outRows : (∑ l,(«D» l *ᵥ orig l) a) = ∑ t,(directionChange (nativeRoot H) «D» t *ᵥ u t) a :=
    (physical_direction_contraction (nativeRoot H) «D» u a).symm
  rw [finite_whitened_covector_stress j G rows H hs hp ξ z x d hd vs a]
  simp only [primaryWaveValue_add,primaryWaveValue_mul]
  change (conn x *ᵥ (fun i => dC^4*phase*v i)) a+
      (∑ t,(directionChange (nativeRoot H) «D» t *ᵥ
        (fun i => dC^2*phase*(Complex.I*(ξ' (e₀ t):ℂ)*v i+dC*u t i))) a)=_
  rw [inRows]
  change (conn x *ᵥ _) a+(∑ l,(«D» l *ᵥ _) a)=_ at algebra
  rw [algebra]
  change dC^2*phase*(Complex.I*(car x *ᵥ v) a+dC*(∑ l,(«D» l *ᵥ orig l) a)+dC^2*(conn x *ᵥ v) a)=_
  rw [outRows]
  exact congrArg (fun t => dC^2*phase*t) measured.symm

/-- Return high-order cancellation to the same uncut wave and the same
physical observation, retaining the true complex exponential and the full
unfrozen divided remainder. -/
theorem finite_whitened_original_trace_factor (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n))
    (rows : X₀ → κ → S) (H : Matrix I₀ I₀ ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X₀) (z x : X₀) (d b : ℝ) (hd : 0<d) (hb : 0<b)
    (s : ℕ) (vs : List PolyCol) (len : vs.length=s+1) :
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let Y := primaryNormalized 1 (W z) d (W x)
    let car := sourceCoordinates W (physicalKernelSymbol j rows ξ)
    let con := sourceCoordinates W (physicalConnectionMatrix j G rows)
    let dir := directionCoordinates W (nativeRoot H)
      (fun i => physicalKernelSymbol j rows (InnerProductSpace.toDual ℝ X₀ (e₀ i)))
    let P := stressOperators 1 H' (W z) car con dir
    CoefficientsVanish P vs → ∀ a,
      let q := fun f => observedStress 1 d H' (W z) Y car con dir f a
      let tails := observedTail (d:ℂ) q (fun i f => eval (fun m => (Y m:ℂ)) (P i f a))
      complexCovectorStress j G (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)) x (rows x a) =
        primaryCarrier H ξ z d x*((d:ℂ)^2*((d:ℂ)/(b:ℂ))^s)*((b:ℂ)^s*(d:ℂ)*tailValue tails 1 vs) := by
  intro W H' ξ' Y car con dir P vanish a q tails
  have actual := finite_whitened_original_trace j G rows H hs hp ξ z x d hd vs a
  change _=(d:ℂ)^2*primaryCarrier H ξ z d x*waveValue (d:ℂ) q vs at actual
  rw [actual]
  have h := observedStress_factor s 1 hd hb (d^2) H' (W z) Y car con dir vs len vanish a
  change ((d^2:ℝ):ℂ)*waveValue (d:ℂ) q vs =
    (((d^2:ℝ):ℂ)*((d:ℂ)/(b:ℂ))^s)*((b:ℂ)^s*(d:ℂ)*tailValue tails 1 vs) at h
  rw [Complex.ofReal_pow] at h
  calc
    _ = primaryCarrier H ξ z d x*((d:ℂ)^2*waveValue (d:ℂ) q vs) := by ring
    _ = _ := by rw [h]; ring

end FullTrace

section OrdinaryPhysicalTrace

variable {n k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} («D» : NormalMeanChart S k F e σ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "I₀" => Fin n
local notation "X₀" => E n
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ

/-- For the finitely purchased spectral window all columns, all
transport equations, and the final uncut original Levi-Civita stress
are read from the same ordinary native sample. Irrationality of every
point in the source is unnecessary: these are only the finite
denominators of the actual spectral matrix already chosen there. -/
theorem ordinary_whitened_physical_trace (order : ℕ) (z : X₀) (hz : z∈«D».domain) (ξ : StrongDual ℝ X₀)
    (b : Fin 2 → StrongDual ℝ X₀) (l : Fin 2 → S) (H : Matrix I₀ I₀ ℂ)
    (sample : NativePhysicalSampleAt «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l H)
    (frame : Module.Basis κ ℝ («D».row z).ker) (dim : Module.finrank ℝ («D».row z).ker=n)
    (ordinary : Module.finrank ℝ (mixedStressPencil «D».stress («D».row z) ξ).ker=2) :
    let pair := nativePhysicalPair «D».stress («D».metric z) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis («D».row z) (fderiv ℝ «D».row z) ξ b l
    let Z := sqrtWeightedColumns (phaseImaginaryWeight H) pair.1
    (∀ u≤3*order+n,∀ v≤3*order+n, ((u:ℝ)+1)*spectralPlus (gramCross Z) (gramDet Z)+
      ((v:ℝ)+1)*spectralMinus (gramCross Z) (gramDet Z) ≠ 0) →
    let rows := materialKernelRows «D» z frame
    let B := nativeRightColumn b
    let L : Matrix (Fin 2) κ ℂ := fun i a => (actualLeftCoordinates («D».row z) frame l (fun i => (sample.2.1 i).1) i a:ℂ)
    let G := F ∘ (e.symm : X₀ → M)
    let car := physicalKernelSymbol «D».stress rows ξ
    let con := physicalConnectionMatrix «D».stress G rows
    let dir := fun i => physicalKernelSymbol «D».stress rows (InnerProductSpace.toDual ℝ X₀ (e₀ i))
    let W := physicalCoframe H sample.2.2.1 sample.2.2.2.2.1
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    let P := stressOperators 1 H' (W z) (sourceCoordinates W car) (sourceCoordinates W con)
      (directionCoordinates W (nativeRoot H) dir)
    let vs := transportCoefficients P (Complex.I • car z) L B 1 (realMatrixC (nativeRoot H)*pair.1) order
    vs.length=order+1 ∧ GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      (∃ tail : List (I₀ → MvPolynomial I₀ ℂ),
        vs = tail ++ [(fun i => C (B i) : I₀ → MvPolynomial I₀ ℂ)]) ∧
      ∀ d β : ℝ, 0<d → 0<β → ∀ x : X₀,∀ a,
        let Y := primaryNormalized 1 (W z) d (W x)
        let q := fun f => observedStress 1 d H' (W z) Y (sourceCoordinates W car) (sourceCoordinates W con)
          (directionCoordinates W (nativeRoot H) dir) f a
        let tails := observedTail (d:ℂ) q (fun i f => eval (fun t => (Y t:ℂ)) (P i f a))
        complexCovectorStress «D».stress G
          (fun y => finitePrimaryCovector 1 H' ξ' (W z) d vs (W y)) x (rows x a) =
          primaryCarrier H ξ z d x*((d:ℂ)^2*((d:ℂ)/(β:ℂ))^order)*
            ((β:ℂ)^order*(d:ℂ)*tailValue tails 1 vs) := by
  intro pair Z paid rows B L G car con dir W H' ξ' P vs
  have ⟨base,sm,within⟩ := materialKernelRows_spec «D» z hz frame
  have reg (a : κ) := ((sm a).contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)
  have tables := native_physical_symbol_tables «D».stress («D».metric z) («D».positive z hz) «D».row z
    («D».onto z hz) ((«D».rowSmooth.contDiffAt («D».openDomain.mem_nhds hz)).differentiableAt (by simp)) frame
    rows base reg within ξ b l sample.1 (fun i => (sample.2.1 i).1)
  have du : (L*symbolColumns (fun i => dir i z) B).transpose=pair.1 := tables.1
  have dt : -(L*symbolColumns (spatialEntries car z) B).transpose=pair.2 := tables.2.1
  have interp : H*pair.1=pair.2 := sample.2.2.2.1
  have gram : (phaseRowGram pair.1 pair.2).PosDef := sample.2.2.2.2.2.2.1
  have rang := marked_ordinary_cokernel «D» z hz ξ b l H sample frame dim ordinary
  have rc (a : κ) (i : I₀) := (mixedStressCovector «D».stress ξ (InnerProductSpace.toDual ℝ X₀ (e₀ i))).differentiableAt.comp z (reg a)
  have canceled := actual_whitened_transport_factor order H sample.2.2.1 sample.2.2.2.2.1 z car con dir L B
    (fun a i => Complex.ofRealCLM.differentiableAt.comp z (rc a i))
    (fun _ _ => Complex.conj_ofReal _) (fun _ _ => Complex.conj_ofReal _)
    (fun i a v => physicalKernelSymbol_fderiv_real «D».stress rows ξ z _ a v (rc a v))
    (fun _ _ _ => Complex.conj_ofReal _) (by rwa [du,dt]) (by rwa [du,dt]) tables.2.2 rang
    (by rw [du]; exact paid)
  rw [du] at canceled
  refine ⟨canceled.1,canceled.2.1,canceled.2.2.1,whitened_seed_retained P _ L b _ order _,?_⟩
  intro d β hd hβ x a
  exact finite_whitened_original_trace_factor «D».stress G rows H sample.2.2.1 sample.2.2.2.2.1 ξ z x d β hd hβ
    order vs canceled.1 canceled.2.2.1 a

end OrdinaryPhysicalTrace
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
