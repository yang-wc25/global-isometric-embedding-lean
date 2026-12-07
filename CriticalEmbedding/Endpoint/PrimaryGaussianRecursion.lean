import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite stress transport for the covector of one primary

All coefficient columns are cotangent columns.  At each degree the image
part uses the range of the same zeroth stress symbol.  Its two missing
equations are solved in the original Gaussian polynomial coordinates.
The list of coefficients is stored in descending order so that adding a new
coefficient preserves every equation that has already been imposed.
-/
noncomputable section

open MvPolynomial Set Filter
open scoped BigOperators Matrix ComplexConjugate Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04

private abbrev Pol (ι : Type*) := MvPolynomial ι ℂ
private abbrev Col (ι ν : Type*) := ν → Pol ι
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Coefficient of the actual Taylor polynomial of one matrix entry.
The direction variable is the original real Cartesian variable. -/
def entryTaylor (a : EuclideanSpace ℝ ι → ℂ) (z : EuclideanSpace ℝ ι) (k : ℕ) : Pol ι :=
  C (k.factorial : ℂ)⁻¹ * ∑ word : Fin k → ι,
    C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun ι ℝ (word l))) *
      ∏ l, X (word l)

theorem entryTaylor_eval (a : EuclideanSpace ℝ ι → ℂ) (z y : EuclideanSpace ℝ ι) (k : ℕ) :
    eval (fun i => (y i:ℂ)) (entryTaylor a z k) =
      (k.factorial:ℂ)⁻¹ * iteratedFDeriv ℝ k a z (fun _ => y) := by
  have expand := CriticalEmbedding.Endpoint.angular_multilinear_expansion (iteratedFDeriv ℝ k a z) y
  rw [entryTaylor,expand]
  simp only [map_mul,eval_C,map_sum,map_prod,eval_X,Complex.real_smul,Complex.ofReal_prod,mul_comm]

theorem entryTaylor_degree (a : EuclideanSpace ℝ ι → ℂ) (z : EuclideanSpace ℝ ι) (k : ℕ) :
    (entryTaylor a z k).totalDegree ≤ k := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply totalDegree_finsetSum_le
  intro word _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  simpa only [totalDegree_X,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using totalDegree_finsetProd Finset.univ (fun l : Fin k => (X (word l) : Pol ι))

/-- Multiplication by a matrix of polynomial coefficients. -/
def polyApply (M : Matrix κ ν (Pol ι)) (f : Col ι ν) : Col ι κ := M *ᵥ f

/-- Real-coordinate polynomials are complexified only in their coefficients. -/
def constMatrix (M : Matrix κ ν ℂ) : Matrix κ ν (Pol ι) := fun a i => C (M a i)

theorem polyApply_add (M : Matrix κ ν (Pol ι)) (f g : Col ι ν) :
    polyApply M (f+g) = polyApply M f+polyApply M g := Matrix.mulVec_add _ _ _

theorem polyApply_neg (M : Matrix κ ν (Pol ι)) (f : Col ι ν) :
    polyApply M (-f) = -polyApply M f := Matrix.mulVec_neg _ _

theorem polyApply_mul (M : Matrix κ ν (Pol ι)) (f : Col ι ν) (r : Pol ι) :
    polyApply M (fun j => f j*r) = fun a => polyApply M f a*r := by
  funext a
  simp only [polyApply,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem constMatrix_coeff (M : Matrix κ ν ℂ) (f : Col ι ν) (e : ι →₀ ℕ) (a : κ) :
    (polyApply (constMatrix M) f a).coeff e = (M *ᵥ (fun j => (f j).coeff e)) a := by
  simp only [polyApply,constMatrix,Matrix.mulVec,dotProduct,coeff_sum,coeff_C_mul]

def RowDegree {α : Type*} (d : ℕ) (f : Col ι α) : Prop := ∀ a,(f a).totalDegree ≤ d

theorem rowDegree_zero {α : Type*} (d : ℕ) : RowDegree (ι:=ι) (α:=α) d 0 := by
  intro a
  simp

theorem rowDegree_mono {α : Type*} {a b : ℕ} {f : Col ι α} (h : RowDegree a f) (ab : a ≤ b) :
    RowDegree b f := fun i => (h i).trans ab

theorem rowDegree_add {α : Type*} {d : ℕ} {f g : Col ι α} (hf : RowDegree d f) (hg : RowDegree d g) :
    RowDegree d (f+g) := fun i => (totalDegree_add _ _).trans (max_le (hf i) (hg i))

theorem rowDegree_neg {α : Type*} {d : ℕ} {f : Col ι α} (h : RowDegree d f) :
    RowDegree d (-f) := by
  intro i
  exact (mem_restrictTotalDegree _).1 ((restrictTotalDegree ι ℂ d).neg_mem ((mem_restrictTotalDegree _).2 (h i)))

theorem polyApply_degree (M : Matrix κ ν (Pol ι)) {k d : ℕ} (matrix : ∀ a i,(M a i).totalDegree ≤ k)
    {f : Col ι ν} (h : RowDegree d f) : RowDegree (k+d) (polyApply M f) := by
  intro a
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (matrix a i) (h i))

theorem constMatrix_degree (M : Matrix κ ν ℂ) {d : ℕ} {f : Col ι ν} (h : RowDegree d f) :
    RowDegree d (polyApply (constMatrix M) f) := by
  simpa only [zero_add] using polyApply_degree (constMatrix M) (k:=0) (fun a i => by simp [constMatrix]) h

/-- Extend a section only to apply it coefficient by coefficient. Its
action on every coefficient that occurs in the complementary solve is
exactly the original section of the range. -/
def complementaryMatrix (M : Matrix κ ν ℂ) : Matrix ν κ ℂ :=
  ((symbolSection M).comp M.mulVecLin.range.subtype.leftInverse).toMatrix'

theorem complementaryMatrix_spec (M : Matrix κ ν ℂ) (y : κ → ℂ) (hy : y ∈ M.mulVecLin.range) :
    M *ᵥ (complementaryMatrix M *ᵥ y) = y := by
  let x : M.mulVecLin.range := ⟨y,hy⟩
  have back := LinearMap.leftInverse_apply_of_inj M.mulVecLin.range.ker_subtype x
  have eq : complementaryMatrix M *ᵥ y = symbolSection M x := by
    change (((symbolSection M).comp M.mulVecLin.range.subtype.leftInverse).toMatrix') *ᵥ y = _
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply]
    exact congrArg (symbolSection M) back
  rw [eq]
  exact symbolSection_spec M x

/-- The whole polynomial forcing lies in the range because its two
left readings vanish, coefficient by coefficient. -/
theorem complementary_polynomial (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (completeRows : M.mulVecLin.range = L.mulVecLin.ker) (f : Col ι κ)
    (left : polyApply (constMatrix L) f = 0) (R : Matrix ν κ ℂ)
    (sectionEq : ∀ y ∈ M.mulVecLin.range, M *ᵥ (R *ᵥ y)=y) :
    polyApply (constMatrix M) (polyApply (constMatrix R) f) = f := by
  funext a
  ext e
  rw [constMatrix_coeff]
  simp only [constMatrix_coeff]
  let y := fun t => (f t).coeff e
  have hy : y ∈ M.mulVecLin.range := by
    rw [completeRows,LinearMap.mem_ker]
    funext t
    have h := congrArg (fun b : Col ι (Fin 2) => (b t).coeff e) left
    simpa only [constMatrix_coeff,Pi.zero_apply,coeff_zero] using h
  exact congrFun (sectionEq y hy) a

/-- The coefficient of the chirp phase gradient in one Cartesian
component. -/
def linearPhaseRow (h : ι → ℂ) : Pol ι := ∑ i,C (h i)*X i

theorem linearPhaseRow_degree (h : ι → ℂ) : (linearPhaseRow h).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  simpa only [totalDegree_C,totalDegree_X,zero_add] using totalDegree_mul (C (h i) : Pol ι) (X i)

private theorem derivative_degree (i : ι) (p : Pol ι) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro e he
  have nz := mem_support_iff.mp he
  rw [coeff_pderiv] at nz
  have raw : p.coeff (e+Finsupp.single i 1) ≠ 0 := by
    intro zero
    exact nz (by rw [zero,zero_mul])
  have h := le_totalDegree (mem_support_iff.mpr raw)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
  have shift : (∑ j,(e + Finsupp.single i 1) j) = (∑ j,e j)+1 := by
    simp [Finset.sum_add_distrib,Finsupp.single_apply]
  omega

/-- The first-order polynomial action after the Gaussian change
x = √(2m)Y. The derivative multiplier is √(2m), and the phase-gradient
multiplier is its inverse. -/
def envelopeRow (m : ℝ) (H : Matrix ι ι ℂ) (a : ι) (p : Pol ι) : Pol ι :=
  C (Real.sqrt (2*m) : ℂ)*pderiv a p +
    C (Complex.I*(Real.sqrt (2*m) : ℂ)⁻¹)*linearPhaseRow (H a)*p

theorem envelopeRow_add (m : ℝ) (H : Matrix ι ι ℂ) (i : ι) (p q : Pol ι) :
    envelopeRow m H i (p+q) = envelopeRow m H i p+envelopeRow m H i q := by
  simp only [envelopeRow,map_add,mul_add]
  ring

theorem envelopeRow_degree (m : ℝ) (H : Matrix ι ι ℂ) (i : ι) {d : ℕ} {p : Pol ι}
    (hp : p.totalDegree ≤ d) : (envelopeRow m H i p).totalDegree ≤ d+1 := by
  have hd : (pderiv i p).totalDegree ≤ d := (derivative_degree i p).trans hp
  unfold envelopeRow
  apply (totalDegree_add _ _).trans (max_le _ _)
  · apply (totalDegree_mul _ _).trans
    simp only [totalDegree_C,zero_add]
    omega
  · apply (totalDegree_mul _ _).trans
    have h := totalDegree_mul (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹)) (linearPhaseRow (H i))
    rw [totalDegree_C,zero_add] at h
    have h' := h.trans (linearPhaseRow_degree (H i))
    omega

/-- Actual Taylor coefficients of a matrix field q(z+dY), written in
the normalized Gaussian variable x = √(2m)Y. -/
def matrixTaylor (m : ℝ) (q : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (z : EuclideanSpace ℝ ι) (k : ℕ) : Matrix κ ν (Pol ι) :=
  fun a i => C ((Real.sqrt (2*m):ℂ)⁻¹^k)*entryTaylor (fun y => q y a i) z k

theorem matrixTaylor_degree (m : ℝ) (q : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (z : EuclideanSpace ℝ ι) (k : ℕ) (a : κ) (i : ν) :
    (matrixTaylor m q z k a i).totalDegree ≤ k := by
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C,zero_add] using entryTaylor_degree (fun y => q y a i) z k

/-- Coefficients of the order j ≥ 2 statement in the paper. The
connection matrix is the signed zeroth-order term of the covariant
derivative. It starts precisely two orders later than the real carrier. -/
def higherStress (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (k : ℕ) (f : Col ι ν) : Col ι κ :=
  polyApply (matrixTaylor m (fun y => Complex.I • carrier y) z (k+2)) f +
  (∑ i, polyApply (matrixTaylor m (direction i) z (k+1)) (fun j => envelopeRow m H i (f j))) +
    polyApply (matrixTaylor m connection z k) f

theorem higherStress_degree (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ) (k : ℕ) (f : Col ι ν)
    {d : ℕ} (hf : RowDegree d f) :
    RowDegree (k+2+d) (higherStress m H z carrier connection direction k f) := by
  apply rowDegree_add (rowDegree_add (polyApply_degree _ (matrixTaylor_degree ..) hf) _) _
  · intro a
    simp only [Finset.sum_apply]
    apply totalDegree_finsetSum_le
    intro i _
    exact (polyApply_degree _ (matrixTaylor_degree ..) (fun j => envelopeRow_degree m H i (hf j)) a).trans
      (by omega)
  · exact rowDegree_mono (polyApply_degree _ (matrixTaylor_degree ..) hf) (by omega)

/-- A scalar polynomial multiplying a fixed cotangent or output column. -/
def rankOne {a : Type*} (v : a → ℂ) (r : Pol ι) : Col ι a := fun j => C (v j)*r

theorem apply_rankOne (M : Matrix κ ν ℂ) (v : ν → ℂ) (r : Pol ι) :
    polyApply (constMatrix M) (rankOne v r) = rankOne (M *ᵥ v) r := by
  funext a
  simp only [polyApply,constMatrix,rankOne,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,mul_assoc]

theorem rankOne_degree {a : Type*} (v : a → ℂ) (r : Pol ι) : RowDegree r.totalDegree (rankOne v r) := by
  intro j
  simpa only [totalDegree_C,zero_add] using totalDegree_mul (C (v j) : Pol ι) r

private theorem rankOne_zero {a : Type*} (r : Pol ι) : rankOne (0:a → ℂ) r = 0 := by
  funext i
  simp [rankOne]

/-- Dᵢ is the centered coefficient of xᵢ in the sum of the spatial
derivative of the carrier symbol and the quadratic phase contribution. -/
def drift (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ) (i : ι) :
    Matrix κ ν ℂ := spatial i + ∑ t, H t i • direction t

theorem drift_column (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    (B : ν → ℂ) (i : ι) :
    drift spatial direction H i *ᵥ B = (firstCoefficient spatial direction B H).col i := by
  funext a
  simp only [drift,Matrix.add_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,firstCoefficient,symbolColumns,Matrix.col,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.mul_apply,mul_comm]

/-- The full first Taylor operator before cokernel projection. The two
terms use the very same directional and spatial matrices as Dᵢ. -/
def firstStress (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    (f : Col ι ν) : Col ι κ :=
  let t : ℂ := Real.sqrt (2*m)
  (∑ i, (C (Complex.I*t⁻¹)*X i) • polyApply (constMatrix (drift spatial direction H i)) f) +
    ∑ i, C t • polyApply (constMatrix (direction i)) (fun j => pderiv i (f j))

theorem firstStress_add (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    (f g : Col ι ν) :
    firstStress m spatial direction H (f+g) = firstStress m spatial direction H f+firstStress m spatial direction H g := by
  have derivative (i : ι) : (fun j => pderiv i ((f+g) j)) =
      (fun j => pderiv i (f j))+(fun j => pderiv i (g j)) := by
    funext j
    exact map_add _ _ _
  simp only [firstStress,derivative,polyApply_add,smul_add,Finset.sum_add_distrib]
  abel

theorem firstStress_degree (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    {f : Col ι ν} {d : ℕ} (hf : RowDegree d f) :
    RowDegree (1+d) (firstStress m spatial direction H f) := by
  apply rowDegree_add
  · intro a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add _ (constMatrix_degree _ hf a)
    simpa only [totalDegree_C,totalDegree_X,zero_add] using
      totalDegree_mul (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹) : Pol ι) (X i)
  · intro a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (constMatrix_degree _ (fun j => (derivative_degree i (f j)).trans (hf j)) a).trans (by omega)

/-- Project the first operator on a rank-one polynomial covector.
The order-zero-in-derivatives and order-one-in-derivatives coefficients
are displayed separately. -/
theorem firstStress_rankOne (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (r : Pol ι) (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      (∑ i,C ((L * firstCoefficient spatial direction B H) a i) *
        (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹)*X i*r)) +
      ∑ i,C ((L * symbolColumns direction B) a i) *
        (C (Real.sqrt (2*m):ℂ)*pderiv i r) := by
  have dp (i : ι) : (fun j => pderiv i (rankOne B r j)) = rankOne B (pderiv i r) := by
    funext j
    simp only [rankOne,pderiv_C_mul]
  have composition (T : Matrix κ ν ℂ) (q : Pol ι) (s : Pol ι) :
      polyApply (constMatrix L) (s • polyApply (constMatrix T) (rankOne B q)) =
        s • rankOne (L *ᵥ (T *ᵥ B)) q := by
    rw [apply_rankOne,polyApply,Matrix.mulVec_smul]
    exact congrArg (s • ·) (apply_rankOne L (T *ᵥ B) q)
  rw [firstStress,polyApply_add]
  simp only [dp,Pi.add_apply,polyApply,Matrix.mulVec_sum,Finset.sum_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change polyApply (constMatrix L) (_ • polyApply _ (rankOne B r)) a = _
    rw [composition,drift_column]
    change _ * (C ((L *ᵥ (firstCoefficient spatial direction B H).col i) a)*r) = _
    change _ * (C ((L * firstCoefficient spatial direction B H) a i)*r) = _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    change polyApply (constMatrix L) (_ • polyApply _ (rankOne B (pderiv i r))) a = _
    rw [composition]
    change _ * (C ((L * symbolColumns direction B) a i)*pderiv i r) = _
    ring

/-- Equations H X = f buy the constant null vector's zero first reading.
This also identifies its complete first action on an arbitrary envelope. -/
theorem firstStress_null (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ) (H : Matrix ι ι ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (sym : H.transpose = H)
    (interp : H*(L*symbolColumns direction B).transpose = -(L*symbolColumns spatial B).transpose)
    (r : Pol ι) (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      gaussianPolynomialDerivative m ((L*symbolColumns direction B) a) r := by
  rw [firstStress_rankOne,firstCoefficient_left spatial direction B L H sym interp]
  simp only [Matrix.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  change _ = C (Real.sqrt (2*m):ℂ)*(∑ i, C ((L*symbolColumns direction B) a i)*pderiv i r)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- In a whitened real chart the conjugate polarization has the opposite
Gaussian creation operator. The order-zero coefficient is the difference
H−conj H = 2mi I. -/
theorem firstStress_conjugate (m : ℝ) (hm : 0<m) (spatial direction : ι → Matrix κ ν ℂ)
    (H : Matrix ι ι ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (U : Matrix ι (Fin 2) ℂ)
    (slope : ∀ a i,(L*symbolColumns direction B) a i = conj (U i a))
    (chirp : ∀ a i,(L*firstCoefficient spatial direction B H) a i =
      (2*(m:ℂ)*Complex.I)*conj (U i a))
    (r : Pol ι) (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      -gaussianPolynomialAdjoint m (U.col a) r := by
  let t : ℂ := Real.sqrt (2*m)
  have tne : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have sq : t*t=2*(m:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (show 0≤2*m by positivity)
  have scalar (z : ℂ) : (2*(m:ℂ)*Complex.I*z)*(Complex.I*t⁻¹) = -(t*z) := by
    calc
      _ = (t*t)*(Complex.I*Complex.I)*z*t⁻¹ := by rw [sq]; ring
      _ = _ := by rw [Complex.I_mul_I]; field_simp [tne] <;> ring
  rw [firstStress_rankOne]
  simp only [slope,chirp]
  change _ = -(C t * ∑ i,C (conj (U i a))*polynomialCreation i r)
  rw [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have rec := congrArg (fun z : ℂ => (C z : Pol ι)) (scalar (conj (U i a)))
  simp only [map_mul,map_neg] at rec
  unfold polynomialCreation
  linear_combination (X i*r)*rec

def conjugateMatrix {a b : Type*} (A : Matrix a b ℂ) : Matrix a b ℂ := fun i j => conj (A i j)

private theorem conjugate_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    conjugateMatrix (A*B) = conjugateMatrix A*conjugateMatrix B := by
  ext i j
  simp [conjugateMatrix,Matrix.mul_apply]

private theorem conjugate_add {a b : Type*} (A B : Matrix a b ℂ) :
    conjugateMatrix (A+B) = conjugateMatrix A+conjugateMatrix B := by
  ext i j
  simp [conjugateMatrix]

private theorem conjugate_symbolColumns (T : ι → Matrix κ ν ℂ) (realT : ∀ i,conjugateMatrix (T i)=T i)
    (B : ν → ℂ) : conjugateMatrix (symbolColumns T B) = symbolColumns T (fun i => conj (B i)) := by
  ext a i
  have he (j : ν) : conj (T i a j) = T i a j := congrFun (congrFun (realT i) a) j
  simp [conjugateMatrix,symbolColumns,Matrix.mulVec,dotProduct,he]

/-- The conjugate drift is a consequence of the interpolation for B
and of the positive normalized imaginary Hessian. It is not a second
transport condition on the conjugate covector. -/
theorem conjugate_drift_of_interpolation (m : ℝ) (spatial direction : ι → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (H : Matrix ι ι ℂ) (B : ν → ℂ)
    (realL : ∀ a i,conj (L a i)=L a i)
    (realT : ∀ i a j,conj (spatial i a j)=spatial i a j)
    (realS : ∀ i a j,conj (direction i a j)=direction i a j)
    (sym : H.transpose=H) (imag : H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix ι ι ℂ))
    (interp : H*(L*symbolColumns direction B).transpose = -(L*symbolColumns spatial B).transpose) :
    let B' := fun i => conj (B i)
    let U := (L*symbolColumns direction B).transpose
    (∀ a i,(L*symbolColumns direction B') a i = conj (U i a)) ∧
    ∀ a i,(L*firstCoefficient spatial direction B' H) a i=(2*(m:ℂ)*Complex.I)*conj (U i a) := by
  intro B' U
  have rL : conjugateMatrix L=L := funext fun a => funext (realL a)
  have rT (i : ι) : conjugateMatrix (spatial i)=spatial i := funext fun a => funext (realT i a)
  have rS (i : ι) : conjugateMatrix (direction i)=direction i := funext fun a => funext (realS i a)
  have conjugated := congrArg conjugateMatrix (firstCoefficient_left spatial direction B L H sym interp)
  have z : conjugateMatrix (0:Matrix (Fin 2) ι ℂ)=0 := by ext; simp [conjugateMatrix]
  simp only [firstCoefficient,conjugate_mul,conjugate_add,rL,conjugate_symbolColumns spatial rT,
    conjugate_symbolColumns direction rS,z] at conjugated
  have trans : L*symbolColumns direction B'=conjugateMatrix (L*symbolColumns direction B) := by
    rw [conjugate_mul,rL,conjugate_symbolColumns direction rS]
  have column (a : Fin 2) (i : ι) : (L*symbolColumns direction B') a i = conj (U i a) := by
    rw [trans]
    rfl
  refine ⟨column,?_⟩
  have diff : L*firstCoefficient spatial direction B' H =
      (L*symbolColumns direction B')*(H-conjugateMatrix H) := by
    have hc : L*symbolColumns spatial B'+(L*symbolColumns direction B')*conjugateMatrix H=0 := by
      simpa only [Matrix.mul_add,← Matrix.mul_assoc] using conjugated
    calc
      _ = L*symbolColumns spatial B'+(L*symbolColumns direction B')*H := by
        simp only [firstCoefficient,Matrix.mul_add,Matrix.mul_assoc]
      _ = (L*symbolColumns spatial B'+(L*symbolColumns direction B')*conjugateMatrix H)+
          (L*symbolColumns direction B')*(H-conjugateMatrix H) := by rw [Matrix.mul_sub]; abel
      _ = _ := by rw [hc,zero_add]
  rw [imag,Matrix.mul_smul,Matrix.mul_one] at diff
  intro a i
  simpa only [Matrix.smul_apply,smul_eq_mul,column] using congrFun (congrFun diff a) i

/-- Matrix polynomials of every order of the stress expansion.
The zeroth matrix below is already multiplied by i. -/
def stressOperators (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ) :
    ℕ → Col ι ν → Col ι κ
  | 0 => polyApply (constMatrix (Complex.I • carrier z))
  | 1 => firstStress m
      (fun i a j => fderiv ℝ (fun y => carrier y a j) z (EuclideanSpace.basisFun ι ℝ i))
      (fun i => direction i z) H
  | k+2 => higherStress m H z carrier connection direction k

theorem stressOperators_degree (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ) (k : ℕ)
    {d : ℕ} {f : Col ι ν} (hf : RowDegree d f) :
    RowDegree (k+d) (stressOperators m H z carrier connection direction k f) := by
  match k with
  | 0 => simpa only [Nat.zero_add] using constMatrix_degree (Complex.I • carrier z) hf
  | 1 => exact firstStress_degree _ _ _ _ hf
  | k+2 => exact higherStress_degree _ _ _ _ _ _ _ _ hf

/-- A finite Cauchy diagonal. The head of the list is the most recent
coefficient, so the operator order increases along the stored list. -/
def coefficientRow (P : ℕ → Col ι ν → Col ι κ) : ℕ → List (Col ι ν) → Col ι κ
  | _, [] => 0
  | s,v::vs => P s v+coefficientRow P (s+1) vs

/-- Every prefix equation of the polynomial, including its constant
coefficient, vanishes as a full output column. -/
def CoefficientsVanish (P : ℕ → Col ι ν → Col ι κ) : List (Col ι ν) → Prop
  | [] => True
  | v::vs => P 0 v+coefficientRow P 1 vs=0 ∧ CoefficientsVanish P vs

/-- The degree of Cⱼ is bounded by 3j, with the original constant B
at the bottom of the list. -/
def GradedCoefficients : List (Col ι ν) → Prop
  | [] => True
  | v::vs => RowDegree (3*vs.length) v ∧ GradedCoefficients vs

theorem coefficientRow_degree (P : ℕ → Col ι ν → Col ι κ)
    (action : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (vs : List (Col ι ν)) (grade : GradedCoefficients vs) (s : ℕ) :
    RowDegree (s+3*(vs.length-1)) (coefficientRow P s vs) := by
  induction vs generalizing s with
  | nil => exact rowDegree_zero _
  | cons v vs ih =>
    obtain ⟨hv,hvs⟩ := grade
    change RowDegree (s+3*vs.length) (P s v+coefficientRow P (s+1) vs)
    apply rowDegree_add (action s _ _ hv)
    cases vs with
    | nil => exact rowDegree_zero _
    | cons u us =>
      exact rowDegree_mono (ih hvs (s+1)) (by simp only [List.length_cons]; omega)

/-- At the next step the image component has degree 3j−2.  These
inequalities hold before applying either of the two inverse operators. -/
theorem finite_forcing_degrees (P : ℕ → Col ι ν → Col ι κ)
    (action : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (L : Matrix (Fin 2) κ ℂ) (vs : List (Col ι ν)) (nonempty : 0<vs.length)
    (grade : GradedCoefficients vs) (v : Col ι ν) (hv : RowDegree (3*vs.length-2) v) :
    RowDegree (3*vs.length-2) (coefficientRow P 1 vs) ∧
    RowDegree (3*vs.length-1) (polyApply (constMatrix L) (P 1 v+coefficientRow P 2 vs)) := by
  refine ⟨rowDegree_mono (coefficientRow_degree P action vs grade 1) (by omega),?_⟩
  apply constMatrix_degree
  apply rowDegree_add (rowDegree_mono (action 1 _ _ hv) (by omega))
  exact rowDegree_mono (coefficientRow_degree P action vs grade 2) (by omega)

/-- Compute one more coefficient with the actual compatible Gaussian
primitive. No unknown coefficient and no next obstruction is provided. -/
def transportStep (P : ℕ → Col ι ν → Col ι κ) (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (vs : List (Col ι ν))
    (R : Matrix ν κ ℂ := complementaryMatrix M) : Col ι ν :=
  let image := -polyApply (constMatrix R) (coefficientRow P 1 vs)
  let g := -polyApply (constMatrix L) (P 1 image + coefficientRow P 2 vs)
  let solved := transportPair (3*vs.length-2) m U (g 0) (g 1)
  image+(rankOne B solved.1+rankOne (fun i => conj (B i)) solved.2)

/-- Fix the real covector and recursively choose all higher cotangent
coefficients, independently of any physical patch cutoff. -/
def transportCoefficients (P : ℕ → Col ι ν → Col ι κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ)
    (j : ℕ) (R : Matrix ν κ ℂ := complementaryMatrix M) : List (Col ι ν) :=
  match j with
  | 0 => [rankOne B 1]
  | k+1 =>
    let vs := transportCoefficients P M L B m U k R
    transportStep P M L B m U vs R :: vs

@[simp] theorem transportCoefficients_length (P : ℕ → Col ι ν → Col ι κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (j : ℕ)
    (R : Matrix ν κ ℂ := complementaryMatrix M) :
    (transportCoefficients P M L B m U j R).length=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [transportCoefficients,List.length_cons,ih]

private theorem advance_transport (P : ℕ → Col ι ν → Col ι κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (hm : 0<m) (U : Matrix ι (Fin 2) ℂ)
    (degree : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (zeroth : P 0=polyApply (constMatrix M)) (first_add : ∀ f g,P 1 (f+g)=P 1 f+P 1 g)
    (completeRows : M.mulVecLin.range=L.mulVecLin.ker)
    (null : M*ᵥB=0) (barNull : M*ᵥ(fun i => conj (B i))=0)
    (hG : (twoColumnGram U).PosDef)
    (read : ∀ f g a,
      polyApply (constMatrix L) (P 1 (rankOne B f+rankOne (fun i => conj (B i)) g)) a =
        gaussianPolynomialDerivative m (U.col a) f-gaussianPolynomialAdjoint m (U.col a) g)
    (vs : List (Col ι ν)) (nonempty : 0<vs.length)
    (reserve : ∀ u ≤ 3*vs.length-2+Fintype.card ι,∀ v ≤ 3*vs.length-2+Fintype.card ι,
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0)
    (R : Matrix ν κ ℂ) (sectionEq : ∀ y ∈ M.mulVecLin.range,M *ᵥ (R *ᵥ y)=y)
    (grade : GradedCoefficients vs) (old : CoefficientsVanish P vs)
    (paid : polyApply (constMatrix L) (coefficientRow P 1 vs)=0) :
    let extended := transportStep P M L B m U vs R :: vs
    GradedCoefficients extended ∧ CoefficientsVanish P extended ∧
      polyApply (constMatrix L) (coefficientRow P 1 extended)=0 := by
  intro extended
  let D := 3*vs.length-2
  let prev := coefficientRow P 1 vs
  let image := -polyApply (constMatrix R) prev
  let g := -polyApply (constMatrix L) (P 1 image+coefficientRow P 2 vs)
  let pair := transportPair D m U (g 0) (g 1)
  let correction := rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2
  have prevDegree : RowDegree D prev := rowDegree_mono (coefficientRow_degree P degree vs grade 1) (by dsimp [D]; omega)
  have imageDegree : RowDegree D image := rowDegree_neg (constMatrix_degree _ prevDegree)
  have forceDegree : RowDegree (3*vs.length-1) g :=
    rowDegree_neg (finite_forcing_degrees P degree L vs nonempty grade image imageDegree).2
  have enough : 3*vs.length-1 ≤ D+1 := by dsimp [D]; omega
  obtain ⟨boundY,boundA,firstRow,secondRow⟩ := transportPair_spec D m hm U hG reserve (g 0) (g 1)
    ((forceDegree 0).trans enough) ((forceDegree 1).trans enough)
  have solve (a : Fin 2) : gaussianPolynomialDerivative m (U.col a) pair.1 -
      gaussianPolynomialAdjoint m (U.col a) pair.2=g a := by
    fin_cases a
    · exact firstRow
    · exact secondRow
  have correctionDegree : RowDegree (3*vs.length) correction := rowDegree_add
    (rowDegree_mono (rankOne_degree B pair.1) (boundA.trans (by dsimp [D]; omega)))
    (rowDegree_mono (rankOne_degree _ pair.2) (boundY.trans (by dsimp [D]; omega)))
  have zeroCorrection : polyApply (constMatrix M) correction=0 := by
    simp only [correction,polyApply_add,apply_rankOne,null,barNull,rankOne_zero,add_zero]
  have imageEq : polyApply (constMatrix M) image= -prev := by
    rw [show image= -polyApply (constMatrix R) prev from rfl,polyApply_neg,
      complementary_polynomial M L completeRows prev paid R sectionEq]
  refine ⟨⟨rowDegree_add (rowDegree_mono imageDegree (by dsimp [D]; omega)) correctionDegree,grade⟩,
    ⟨?_,old⟩,?_⟩
  · change P 0 (image+correction)+prev=0
    rw [zeroth,polyApply_add,imageEq,zeroCorrection,add_zero,neg_add_cancel]
  · change polyApply (constMatrix L) (P 1 (image+correction)+coefficientRow P 2 vs)=0
    rw [first_add]
    have grouping : P 1 image+P 1 correction+coefficientRow P 2 vs =
        P 1 correction+(P 1 image+coefficientRow P 2 vs) := by abel
    rw [grouping,polyApply_add]
    exact funext fun a => by
      change polyApply (constMatrix L) (P 1 correction) a+_=0
      rw [read pair.1 pair.2,solve]
      exact neg_add_cancel _

/-- Full finite recursion for the actual Taylor operators. The
imaginary Hessian is expressed in a real whitened chart. All spectral
denominators are bought up to one finite degree before running the
recursion. None of its equations is an input. -/
theorem actual_stress_transport_coefficients [DecidableEq ι] (S : ℕ) (m : ℝ) (hm : 0<m)
    (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) :
    let T := fun i a j => fderiv ℝ (fun y => carrier y a j) z (EuclideanSpace.basisFun ι ℝ i)
    let A := fun i => direction i z
    let M := Complex.I • carrier z
    let U := (L*symbolColumns A B).transpose
    let P := stressOperators m H z carrier connection direction
    (∀ a i,conj (L a i)=L a i) → (∀ i a j,conj (T i a j)=T i a j) →
    (∀ i a j,conj (A i a j)=A i a j) → (∀ a j,conj (carrier z a j)=carrier z a j) →
    H.transpose=H → H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix ι ι ℂ) →
    H*U= -(L*symbolColumns T B).transpose → carrier z *ᵥ B=0 →
    M.mulVecLin.range=L.mulVecLin.ker → (twoColumnGram U).PosDef →
    (∀ u ≤ 3*S+Fintype.card ι,∀ v ≤ 3*S+Fintype.card ι,
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0) →
    ∀ R : Matrix ν κ ℂ, (∀ y ∈ M.mulVecLin.range, M *ᵥ (R *ᵥ y)=y) → ∀ j ≤ S,
      let coeffs := transportCoefficients P M L B m U j R
      coeffs.length=j+1 ∧ GradedCoefficients coeffs ∧ CoefficientsVanish P coeffs ∧
        polyApply (constMatrix L) (coefficientRow P 1 coeffs)=0 := by
  intro T A M U P rL rT rA rM sym imag interp null completeRows pos reserve
  have conjug := conjugate_drift_of_interpolation m T A L H B rL rT rA sym imag interp
  have barNull : carrier z *ᵥ (fun i => conj (B i))=0 := by
    funext a
    have e := congrArg conj (congrFun null a)
    simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,rM,Pi.zero_apply,map_zero] using e
  have zeroB : M*ᵥB=0 := by simp [M,Matrix.smul_mulVec,null]
  have zeroBar : M*ᵥ(fun i => conj (B i))=0 := by simp [M,Matrix.smul_mulVec,barNull]
  have linearFirst (f g : Col ι ν) : P 1 (f+g)=P 1 f+P 1 g := firstStress_add m T A H f g
  have read (f g : Pol ι) (a : Fin 2) :
      polyApply (constMatrix L) (P 1 (rankOne B f+rankOne (fun i => conj (B i)) g)) a =
        gaussianPolynomialDerivative m (U.col a) f-gaussianPolynomialAdjoint m (U.col a) g := by
    rw [linearFirst,polyApply_add]
    change polyApply (constMatrix L) (firstStress m T A H (rankOne B f)) a+
      polyApply (constMatrix L) (firstStress m T A H (rankOne (fun i => conj (B i)) g)) a=_
    rw [firstStress_null m T A H L B sym interp,firstStress_conjugate m hm T A H L _ U conjug.1 conjug.2]
    exact (sub_eq_add_neg _ _).symm
  intro R sectionEq j
  induction j with
  | zero =>
    intro _
    refine ⟨rfl,⟨rowDegree_mono (rankOne_degree B 1) (by simp),trivial⟩,⟨?_,trivial⟩,?_⟩
    · change polyApply (constMatrix M) (rankOne B 1)+0=0
      rw [apply_rankOne,zeroB,rankOne_zero,add_zero]
    · change polyApply (constMatrix L) (firstStress m T A H (rankOne B 1)+0)=0
      rw [add_zero]
      funext a
      rw [firstStress_null m T A H L B sym interp]
      change (Real.sqrt (2*m):ℂ) • (∑ i,C ((L*symbolColumns A B) a i)*pderiv i (1:Pol ι))=0
      simp
  | succ j ih =>
    intro small
    obtain ⟨len,grade,old,paid⟩ := ih (by omega)
    refine ⟨transportCoefficients_length ..,?_⟩
    apply advance_transport P M L B m hm U
      (fun k d f hf => stressOperators_degree _ _ _ _ _ _ k hf) rfl linearFirst completeRows
      zeroB zeroBar pos read _ (by rw [len]; omega) _ R sectionEq grade old paid
    intro u hu v hv
    rw [len] at hu hv
    exact reserve u (by omega) v (by omega)

section Observation
variable {A V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Finite superposition in physical order. Reversing the stored
coefficient list does not change which power belongs to which field. -/
def waveValue (t : ℂ) (observe : A → V) : List A → V
  | [] => 0
  | v::vs => t^vs.length • observe v + waveValue t observe vs

/-- One divided Taylor tail for each coefficient of the same wave. -/
def tailValue (Q : ℕ → A → V) : ℕ → List A → V
  | _,[] => 0
  | k,v::vs => Q k v+tailValue Q (k+1) vs

private theorem tailValue_step (t : ℂ) (E Q : ℕ → A → V)
    (advance : ∀ k f,Q k f=E k f+t • Q (k+1) f) (k : ℕ) (vs : List A) :
    tailValue Q k vs=tailValue E k vs+t • tailValue Q (k+1) vs := by
  induction vs generalizing k with
  | nil => simp [tailValue]
  | cons v vs ih =>
    rw [tailValue,advance,ih (k+1)]
    simp only [tailValue,smul_add]
    abel

private theorem evaluation_tail (P : ℕ → Col ι ν → Col ι κ) (x : ι → ℂ) (a : κ)
    (k : ℕ) (vs : List (Col ι ν)) :
    tailValue (fun k f => eval x (P k f a)) k vs=eval x (coefficientRow P k vs a) := by
  induction vs generalizing k with
  | nil => simp [coefficientRow,tailValue]
  | cons v vs ih => simp only [coefficientRow,tailValue,Pi.add_apply,map_add,ih]

/-- Exact observer identity for any width-dependent realization of
the differential operator. After cancellation no component of the
physical Taylor remainder is discarded. -/
theorem waveValue_eq_surviving_tails (P : ℕ → Col ι ν → Col ι κ)
    (x : ι → ℂ) (a : κ) (d : ℂ) (Q : ℕ → Col ι ν → ℂ)
    (advance : ∀ k f,Q k f=eval x (P k f a)+d*Q (k+1) f)
    (vs : List (Col ι ν)) (vanish : CoefficientsVanish P vs) :
    waveValue d (Q 0) vs=d^vs.length*tailValue Q 1 vs := by
  induction vs with
  | nil => simp [waveValue,tailValue]
  | cons v vs ih =>
    obtain ⟨zero,old⟩ := vanish
    have z : eval x (P 0 v a)+eval x (coefficientRow P 1 vs a)=0 := by
      simpa only [Pi.add_apply,Pi.zero_apply,map_add,map_zero] using congrArg (fun f : Col ι κ => eval x (f a)) zero
    have tail := tailValue_step d (fun k f => eval x (P k f a)) Q advance 1 vs
    rw [evaluation_tail] at tail
    rw [waveValue,ih old,advance 0,tail,List.length_cons,pow_succ]
    change d^vs.length*(_+_)+d^vs.length*(_+d*_)=_*(_+_)
    linear_combination d^vs.length*z

/-- The tails in the exact identity are determined by the actual
observation at d, including the variable stress kernel and connection.
This difference quotient is used for the identity only. Its price at
the removable singularity is supplied by the genuine segment Taylor
estimate below. -/
def observedTail (d : ℂ) (Q : A → ℂ) (P : ℕ → A → ℂ) (k : ℕ) (v : A) : ℂ :=
  (d^k)⁻¹*(Q v-∑ l ∈ Finset.range k,d^l*P l v)

theorem observedTail_step (d : ℂ) (hd : d ≠ 0) (Q : A → ℂ) (P : ℕ → A → ℂ)
    (k : ℕ) (v : A) :
    observedTail d Q P k v=P k v+d*observedTail d Q P (k+1) v := by
  simp only [observedTail,Finset.sum_range_succ,pow_succ]
  field_simp [hd,pow_ne_zero k hd]
  <;> ring

/-- All three observer coefficients are evaluated at z+dY, whereas
the covector polynomial and its derivatives are evaluated in the original
normalized coordinates x=√(2m)Y. -/
def observedStress (m d : ℝ) (H : Matrix ι ι ℂ) (z x : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (f : Col ι ν) (a : κ) : ℂ :=
  let atx := z + (d*(Real.sqrt (2*m))⁻¹) • x
  let y := fun i => (x i:ℂ)
  let v := fun j => eval y (f j)
  Complex.I*(carrier atx *ᵥ v) a +
    (d:ℂ)*(∑ i,(direction i atx *ᵥ fun j => eval y (envelopeRow m H i (f j))) a) +
    (d:ℂ)^2*(connection atx *ᵥ v) a

/-- Reinsert the width w in the uncut observed stress. The coefficient
of w(d/b)^S is exactly b^S d times the sum of the unscaled Taylor tails.
The identity still contains the full z+dY coefficients. -/
theorem observedStress_factor (S : ℕ) (m : ℝ) {d b : ℝ} (hd : 0<d) (hb : 0<b) (w : ℝ)
    (H : Matrix ι ι ℂ) (z x : EuclideanSpace ℝ ι)
    (carrier connection : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (direction : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (vs : List (Col ι ν)) (len : vs.length=S+1)
    (cancel : CoefficientsVanish (stressOperators m H z carrier connection direction) vs) (a : κ) :
    let P := stressOperators m H z carrier connection direction
    let q := fun f => observedStress m d H z x carrier connection direction f a
    let tails := observedTail (d:ℂ) q (fun k f => eval (fun i => (x i:ℂ)) (P k f a))
    (w:ℂ)*waveValue (d:ℂ) q vs =
      ((w:ℂ)*((d:ℂ)/(b:ℂ))^S)*((b:ℂ)^S*(d:ℂ)*tailValue tails 1 vs) := by
  intro P q tails
  have dn : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have bn : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have zero : tails 0=q := by funext f; simp [tails,observedTail]
  have eq := waveValue_eq_surviving_tails P (fun i => (x i:ℂ)) a (d:ℂ) tails
    (observedTail_step (d:ℂ) dn q _) vs cancel
  rw [zero,len] at eq
  rw [eq,pow_succ,div_pow]
  field_simp [pow_ne_zero S bn]
  <;> ring

end Observation

section ActualGeometry
open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence GlobalEmbedding.Paper GlobalEmbedding.Offline

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
local notation "X₀" => E n

/-- The true matrix of one stress symbol in a moving kernel frame.
A cotangent basis vector is a dual direction in the base manifold,
while q ranges over the current kernel of the divided shape. -/
def physicalKernelSymbol (j : W ≃ₗ[ℝ] SymmetricSquare X₀) (rows : X₀ → κ → W)
    (ξ : StrongDual ℝ X₀) (x : X₀) : Matrix κ (Fin n) ℂ :=
  fun a i => (mixedStressCovector j ξ
    (InnerProductSpace.toDual ℝ X₀ (EuclideanSpace.basisFun (Fin n) ℝ i)) (rows x a) : ℝ)

/-- The connection input is measured by the covariant stress of the
actual constant coordinate covector. Its ordinary partial derivative is
zero, so this retains exactly the Christoffel term, with its sign. -/
def physicalConnectionMatrix (j : W ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n))
    (rows : X₀ → κ → W) (x : X₀) : Matrix κ (Fin n) ℂ :=
  fun a i => (homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x (rows x a) : ℝ)

theorem physicalKernelSymbol_fderiv_real (j : W ≃ₗ[ℝ] SymmetricSquare X₀)
    (rows : X₀ → κ → W) (ξ : StrongDual ℝ X₀) (z v : X₀) (a : κ) (i : Fin n)
    (reg : DifferentiableAt ℝ (fun y => mixedStressCovector j ξ
      (InnerProductSpace.toDual ℝ X₀ (EuclideanSpace.basisFun (Fin n) ℝ i)) (rows y a)) z) :
    conj (fderiv ℝ (fun y => physicalKernelSymbol j rows ξ y a i) z v) =
      fderiv ℝ (fun y => physicalKernelSymbol j rows ξ y a i) z v := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z reg.hasFDerivAt
  change conj (fderiv ℝ (Complex.ofRealCLM ∘ _) z v) = fderiv ℝ (Complex.ofRealCLM ∘ _) z v
  rw [h.fderiv]
  exact Complex.conj_ofReal _

/-- Finite transport on the actual stress pencil. The equations are
provided by the directly constructed covector family at every order
up to S. The resulting identity uses the very same observed kernel
frame in the unfrozen operator and the surviving divided tails. -/
theorem physical_kernel_transport_factor (S : ℕ) (m : ℝ) (hm : 0<m)
    (j : W ≃ₗ[ℝ] SymmetricSquare X₀) (G : X₀ → E (criticalDim n)) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (shape : X₀ → W →L[ℝ] Y)
    (frame : ∀ x,Module.Basis κ ℝ (shape x).ker) (ξ : StrongDual ℝ X₀)
    (L : Matrix (Fin 2) κ ℂ) (B : Fin n → ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (z : X₀) :
    let rows := fun x a => (frame x a : W)
    let car := physicalKernelSymbol j rows ξ
    let conn := physicalConnectionMatrix j G rows
    let dir := fun i => physicalKernelSymbol j rows
      (InnerProductSpace.toDual ℝ X₀ (EuclideanSpace.basisFun (Fin n) ℝ i))
    let T := fun i a l => fderiv ℝ (fun y => car y a l) z (EuclideanSpace.basisFun (Fin n) ℝ i)
    let M := Complex.I • car z
    let U := (L*symbolColumns (fun i => dir i z) B).transpose
    let P := stressOperators m H z car conn dir
    (∀ a i,conj (L a i)=L a i) →
    (∀ a i,DifferentiableAt ℝ (fun y => mixedStressCovector j ξ
      (InnerProductSpace.toDual ℝ X₀ (EuclideanSpace.basisFun (Fin n) ℝ i)) (rows y a)) z) →
    H.transpose=H → H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix (Fin n) (Fin n) ℂ) →
    H*U= -(L*symbolColumns T B).transpose → car z *ᵥ B=0 →
    M.mulVecLin.range=L.mulVecLin.ker → (twoColumnGram U).PosDef →
    (∀ u ≤ 3*S+n,∀ v ≤ 3*S+n,
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0) →
    let vs := transportCoefficients P M L B m U S
    GradedCoefficients vs ∧ CoefficientsVanish P vs ∧
      ∀ d b : {r:ℝ // 0<r},∀ w : ℝ,∀ x : X₀,∀ a,
        let q := fun f => observedStress m d H z x car conn dir f a
        let tails := observedTail ((d:ℝ):ℂ) q (fun k f => eval (fun i => (x i:ℂ)) (P k f a))
        (w:ℂ)*waveValue ((d:ℝ):ℂ) q vs = ((w:ℂ)*(((d:ℝ):ℂ)/((b:ℝ):ℂ))^S)*
          (((b:ℝ):ℂ)^S*((d:ℝ):ℂ)*tailValue tails 1 vs) := by
  intro rows car conn dir T M U P realL spatial sym imag interp null completeRows pos reserve vs
  have solved := actual_stress_transport_coefficients S m hm H z car conn dir L B realL
    (fun i a l => physicalKernelSymbol_fderiv_real j rows ξ z _ a l (spatial a l))
    (fun _ _ _ => Complex.conj_ofReal _) (fun _ _ => Complex.conj_ofReal _)
    sym imag interp null completeRows pos (by simpa only [Fintype.card_fin] using reserve) (complementaryMatrix M) (complementaryMatrix_spec M) S le_rfl
  refine ⟨solved.2.1,solved.2.2.1,?_⟩
  intro d b w x a
  exact observedStress_factor S m d.property b.property w H z x car conn dir vs solved.1 solved.2.2.1 a

end ActualGeometry

section DividedTaylor
open GlobalEmbedding.Offline
open scoped ContDiff

/-- One true scalar Taylor coefficient along the physical ray with the
dimensionless direction fixed while the width varies. -/
def rayCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℂ) (z v : E) (k : ℕ) : ℂ :=
  (k.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ k q z (fun _ => v)

theorem frechetTaylor_eq_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℂ) (z v : E) (d : ℝ) (k : ℕ) :
    frechetTaylor q k z (d • v) = ∑ l ∈ Finset.range (k+1),(d:ℂ)^l*rayCoefficient q z v l := by
  apply Finset.sum_congr rfl
  intro l _
  have scale := (iteratedFDeriv ℝ l q z).toMultilinearMap.map_smul_univ
    (fun _ : Fin l => d) (fun _ => v)
  change iteratedFDeriv ℝ l q z (fun _ => d • v)=_ at scale
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at scale
  rw [scale]
  simp only [rayCoefficient,Complex.real_smul,Complex.ofReal_pow]
  ring

/-- A width-independent upper bound for the *divided* difference of an
actual stress-matrix entry, requiring its last raw derivative only on
the observer segment. beta is the number of buffer powers available for
that entry; in particular it can be k rather than k+1. -/
theorem divided_ray_entry_price {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℂ) (z v : E) (d b : {r:ℝ // 0<r}) (k beta : ℕ) (C₀ : ℝ)
    (smooth : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (k+1) q (z+t • ((d:ℝ) • v)))
    (fee : ∀ t ∈ Icc (0:ℝ) 1, (b:ℝ)^beta*
      ‖iteratedFDeriv ℝ (k+1) q (z+t • ((d:ℝ) • v))‖ ≤ C₀) :
    let rem := (((d:ℝ):ℂ)^(k+1))⁻¹*(q (z+(d:ℝ) • v) -
      ∑ l ∈ Finset.range (k+1),((d:ℝ):ℂ)^l*rayCoefficient q z v l)
    (b:ℝ)^beta * ‖rem‖ ≤ C₀*‖v‖^(k+1)/(k.factorial:ℝ) := by
  intro rem
  have bp : 0<(b:ℝ)^beta := pow_pos b.property _
  have dp : 0<(d:ℝ)^(k+1) := pow_pos d.property _
  have paid := norm_sub_frechetTaylor_le_of_contDiffAt z ((d:ℝ) • v) (C₀/(b:ℝ)^beta) smooth
    (fun t ht => (le_div_iff₀ bp).2 (by simpa only [mul_comm] using fee t ht))
  rw [frechetTaylor_eq_ray,norm_smul,Real.norm_eq_abs,abs_of_pos d.property,mul_pow] at paid
  change (b:ℝ)^beta * ‖(((d:ℝ):ℂ)^(k+1))⁻¹*(q _ - _)‖ ≤ _
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos d.property]
  calc
    _ ≤ (b:ℝ)^beta*(((d:ℝ)^(k+1))⁻¹*
        (C₀/(b:ℝ)^beta*((d:ℝ)^(k+1)*‖v‖^(k+1))/(k.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (inv_nonneg.mpr dp.le)) bp.le
    _ = _ := by field_simp [bp.ne',dp.ne',Nat.factorial_ne_zero] <;> ring

/-- The price above applies to exactly the Taylor matrix used in Pⱼ,
including the Gaussian unit conversion. -/
theorem matrixTaylor_eval (m : ℝ) (q : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (z x : EuclideanSpace ℝ ι) (k : ℕ) (a : κ) (j : ν) :
    eval (fun i => (x i:ℂ)) (matrixTaylor m q z k a j) =
      rayCoefficient (fun y => q y a j) z ((Real.sqrt (2*m))⁻¹ • x) k := by
  let L := iteratedFDeriv ℝ k (fun y => q y a j) z
  have scale := L.toMultilinearMap.map_smul_univ (fun _ : Fin k => (Real.sqrt (2*m))⁻¹) (fun _ => x)
  change L (fun _ => (Real.sqrt (2*m))⁻¹ • x)=_ at scale
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at scale
  simp only [matrixTaylor,map_mul,eval_C,entryTaylor_eval,rayCoefficient]
  change _ = (k.factorial:ℝ)⁻¹ • L (fun _ => (Real.sqrt (2*m))⁻¹ • x)
  rw [scale]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

/-- Physical matrix entries inherit the native buffer price at every
nonconstant order. Both the derivative segment and all subtracted terms
use the same observer and the same matrix. -/
theorem divided_matrix_entry_price (m : ℝ) (q : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (z x : EuclideanSpace ℝ ι) (a : κ) (j : ν) (d b : {r:ℝ // 0<r}) (k beta : ℕ) (C₀ : ℝ) :
    let v := (Real.sqrt (2*m))⁻¹ • x
    (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ (k+1) (fun y => q y a j) (z+t • ((d:ℝ) • v))) →
    (∀ t ∈ Icc (0:ℝ) 1, (b:ℝ)^beta*‖iteratedFDeriv ℝ (k+1) (fun y => q y a j)
      (z+t • ((d:ℝ) • v))‖ ≤ C₀) →
    (b:ℝ)^beta*‖(((d:ℝ):ℂ)^(k+1))⁻¹*(q (z+(d:ℝ) • v) a j -
      ∑ l ∈ Finset.range (k+1),((d:ℝ):ℂ)^l*
        eval (fun i => (x i:ℂ)) (matrixTaylor m q z l a j))‖ ≤ C₀*‖v‖^(k+1)/(k.factorial:ℝ) := by
  intro v reg fee
  simp only [matrixTaylor_eval]
  exact divided_ray_entry_price (fun y => q y a j) z v d b k beta C₀ reg fee

end DividedTaylor

/-!
# Buffer powers in the finite primary transport coefficients

The image part of Cⱼ has one less inverse buffer power than its full null
part. The formulas below compute bʲCⱼ directly from the normalized symbol
Taylor operators, without division by b, so they extend to b=0 on an early
compact material menu. A single transverse minor supplies the smooth image
section on that menu.
-/
open scoped ContDiff

section FixedMinor
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- Smooth on the open set of the fixed minor. The source and output
probes are kept unchanged as the symbol moves. -/
def pivotComplement (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ) (M : Matrix κ ν ℂ) : Matrix ν κ ℂ :=
  cols*(probe*M*cols)⁻¹*probe

/-- The square pivot covers the entire image when the rank has the
registered upper bound. No choice of a moving basis is made. -/
theorem pivotComplement_spec (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ) (M : Matrix κ ν ℂ)
    (unit : IsUnit (probe*M*cols).det)
    (rank : Module.finrank ℂ M.mulVecLin.range ≤ Fintype.card τ) :
    ∀ y ∈ M.mulVecLin.range,M *ᵥ (pivotComplement probe cols M *ᵥ y)=y := by
  let A := M*cols
  let H := probe*M*cols
  have hinj : Function.Injective H.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.isUnit_iff_isUnit_det.mpr unit)
  have inj : Function.Injective A.mulVecLin := by
    intro u v huv
    apply hinj
    change (probe*M*cols)*ᵥu=(probe*M*cols)*ᵥv
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact congrArg (probe *ᵥ ·) huv
  have subset : A.mulVecLin.range ≤ M.mulVecLin.range := by
    rintro y ⟨v,rfl⟩
    exact ⟨cols*ᵥv,Matrix.mulVec_mulVec ..⟩
  have eqRange := Submodule.eq_of_le_of_finrank_le subset
    (rank.trans_eq (by rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card]))
  intro y hy
  rw [← eqRange] at hy
  obtain ⟨v,rfl⟩ := hy
  have h : H⁻¹ *ᵥ (probe *ᵥ (A *ᵥ v))=v := by
    change (probe*M*cols)⁻¹ *ᵥ (probe *ᵥ ((M*cols)*ᵥv))=v
    rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ unit,Matrix.one_mulVec]
  change M *ᵥ ((cols*H⁻¹*probe)*ᵥ (A*ᵥv))=A*ᵥv
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h]
  exact Matrix.mulVec_mulVec .. 

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}

private theorem matrix_entry_product {a b c : Type*} [Fintype b]
    {A : Z → Matrix a b ℂ} {B : Z → Matrix b c ℂ}
    (ha : ∀ i j,ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (hb : ∀ i j,ContDiffOn ℝ ∞ (fun z => B z i j) Ω) (i : a) (j : c) :
    ContDiffOn ℝ ∞ (fun z => (A z*B z) i j) Ω := by
  exact ContDiffOn.sum fun k _ => (ha i k).mul (hb k j)

private theorem pivot_det_smooth {A : Z → Matrix τ τ ℂ}
    (h : ∀ i j,ContDiffOn ℝ ∞ (fun z => A z i j) Ω) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) Ω := by
  simp only [Matrix.det_apply']
  fun_prop

/-- The right inverse used by the coefficient recursion is differentiable
on the whole nonvanishing pivot, including where different singular values
of the rectangular symbol happen to coincide. -/
theorem pivotComplement_smooth (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ)
    {M : Z → Matrix κ ν ℂ} (smooth : ∀ a i,ContDiffOn ℝ ∞ (fun z => M z a i) Ω)
    (unit : ∀ z ∈ Ω,(probe*M z*cols).det ≠ 0) (i : ν) (a : κ) :
    ContDiffOn ℝ ∞ (fun z => pivotComplement probe cols (M z) i a) Ω := by
  let A := fun z => probe*M z*cols
  have mat (r s : τ) : ContDiffOn ℝ ∞ (fun z => A z r s) Ω :=
    matrix_entry_product (matrix_entry_product (fun _ _ => contDiffOn_const) smooth)
      (fun _ _ => contDiffOn_const) r s
  have inv (r s : τ) : ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ r s) Ω := by
    have adj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate r s) Ω := by
      simp only [Matrix.adjugate_apply]
      apply pivot_det_smooth
      intro t u
      by_cases h : t=s
      · subst t; simp only [Matrix.updateRow_self]; fun_prop
      · simp only [Matrix.updateRow_ne h]; exact mat t u
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
    exact ((pivot_det_smooth mat).inv unit).mul adj
  exact matrix_entry_product (matrix_entry_product (fun _ _ => contDiffOn_const) inv)
    (fun _ _ => contDiffOn_const) i a

end FixedMinor

/-- The finite Cartesian primitive and the finite curl inverse are linear
in both incoming rows. Their material dependence is kept fixed here. -/
theorem slicePrimitive_scale (T : Module.End ℂ (Pol ι)) (u : Pol ι) (a : ℂ)
    (n k : ℕ) (f : Pol ι) : slicePrimitive T u n k (a • f)=a • slicePrimitive T u n k f := by
  induction n generalizing k f with
  | zero => simp [slicePrimitive]
  | succ n ih =>
    simp only [slicePrimitive,map_smul,ih,mul_smul_comm,← smul_sub,smul_comm a]

theorem cartesianPrimitive_scale (D : ℕ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ)
    (L : Matrix (Fin 2) ι ℂ) (a : ℂ) (f g : Pol ι) :
    cartesianPrimitive D m U L (a • f) (a • g)=a • cartesianPrimitive D m U L f g := by
  simp only [cartesianPrimitive,slicePrimitive_scale,map_smul,← smul_sub,← smul_add]

theorem transportPair_scale (D : ℕ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (a : ℂ) (f g : Pol ι) :
    transportPair D m U (a • f) (a • g) =
      (a • (transportPair D m U f g).1,a • (transportPair D m U f g).2) := by
  simp only [transportPair,map_smul,← smul_sub,← smul_add,cartesianPrimitive_scale]

theorem rankOne_scale {α : Type*} (v : α → ℂ) (a : ℂ) (f : Pol ι) :
    rankOne v (a • f)=a • rankOne v f := by
  funext j
  simp only [rankOne,Pi.smul_apply,mul_smul_comm]

theorem polyApply_scale (M : Matrix κ ν (Pol ι)) (a : ℂ) (f : Col ι ν) :
    polyApply M (a • f)=a • polyApply M f := Matrix.mulVec_smul _ _ _

/-- The normalized labels are exactly bʲ times the corresponding physical
coefficients, including the unchanged constant label. -/
def normalizeHistory (b : ℂ) : List (Col ι ν) → List (Col ι ν)
  | [] => []
  | v::vs => (b^vs.length • v)::normalizeHistory b vs

@[simp] theorem normalizeHistory_length (b : ℂ) (vs : List (Col ι ν)) :
    (normalizeHistory b vs).length=vs.length := by induction vs <;> simp [normalizeHistory,*]

/-- The positive-order operators acting on normalized data carry bᵏ⁻¹.
In particular P₁ has no buffer denominator. -/
def normalizedOperator (b : ℂ) (P : ℕ → Col ι ν → Col ι κ) (k : ℕ) (v : Col ι ν) :
    Col ι κ := b^(k-1) • P k v

/-- The common power of a complete Cauchy diagonal, before either
inverse is applied. Only nonnegative powers occur, even for empty lists. -/
theorem normalized_coefficientRow (P : ℕ → Col ι ν → Col ι κ)
    (scale : ∀ k a f,P k (a • f)=a • P k f) (b : ℂ)
    (s : ℕ) (hs : 0<s) (vs : List (Col ι ν)) :
    coefficientRow (normalizedOperator b P) s (normalizeHistory b vs) =
      b^(s+vs.length-2) • coefficientRow P s vs := by
  induction vs generalizing s with
  | nil => simp [normalizeHistory,coefficientRow]
  | cons v vs ih =>
    have e : s-1+vs.length=s+(vs.length+1)-2 := by omega
    have e' : (s+1)+vs.length-2=s+(vs.length+1)-2 := by omega
    simp only [normalizeHistory,coefficientRow,normalizedOperator,scale,smul_smul,← pow_add,
      List.length_cons,smul_add]
    rw [ih (s+1) (by omega),e,e']

/-- Compute the next normalized image and full covector from the
normalized prior list using nonnegative powers only. The displayed b
on the first forcing is what distinguishes the null and image prices. -/
def normalizedParts (Q : ℕ → Col ι ν → Col ι κ) (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ) (vs : List (Col ι ν)) :
    Col ι ν × Col ι ν :=
  let image := -polyApply (constMatrix R) (coefficientRow Q 1 vs)
  let g := -polyApply (constMatrix L) (b • Q 1 image + coefficientRow Q 2 vs)
  let pair := transportPair (3*vs.length-2) m U (g 0) (g 1)
  (image,b • image+(rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2))

theorem normalizedParts_eq_raw (P : ℕ → Col ι ν → Col ι κ)
    (scale : ∀ k a f,P k (a • f)=a • P k f) (R : Matrix ν κ ℂ)
    (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ) (vs : List (Col ι ν)) (nonempty : 0<vs.length) :
    let paid := normalizedParts (normalizedOperator b P) R L B m U b (normalizeHistory b vs)
    let image := -polyApply (constMatrix R) (coefficientRow P 1 vs)
    paid.1=b^(vs.length-1) • image ∧ paid.2=b^vs.length • transportStep P M L B m U vs R := by
  intro paid image
  let g := -polyApply (constMatrix L) (P 1 image+coefficientRow P 2 vs)
  let pair := transportPair (3*vs.length-2) m U (g 0) (g 1)
  have diag₁ := normalized_coefficientRow P scale b 1 (by decide) vs
  have diag₂ := normalized_coefficientRow P scale b 2 (by decide) vs
  rw [show 1+vs.length-2=vs.length-1 by omega] at diag₁
  rw [show 2+vs.length-2=vs.length by omega] at diag₂
  have imageEq : -polyApply (constMatrix R)
      (coefficientRow (normalizedOperator b P) 1 (normalizeHistory b vs))=b^(vs.length-1) • image := by
    rw [diag₁,polyApply_scale,smul_neg]
  have one : b*b^(vs.length-1)=b^vs.length := by
    rw [← pow_succ',Nat.sub_add_cancel nonempty]
  have measured : -polyApply (constMatrix L)
      (b • normalizedOperator b P 1 (b^(vs.length-1) • image)+
        coefficientRow (normalizedOperator b P) 2 (normalizeHistory b vs))=b^vs.length • g := by
    simp only [normalizedOperator,Nat.sub_self,pow_zero,one_smul,scale,smul_smul,one,diag₂,
      ← smul_add,polyApply_scale,smul_neg,g]
  refine ⟨imageEq,?_⟩
  dsimp only [paid,normalizedParts]
  rw [imageEq,measured,normalizeHistory_length]
  simp only [Pi.smul_apply,transportPair_scale,rankOne_scale,smul_smul,one]
  change _=b^vs.length • (image+(rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2))
  simp only [smul_add]

/-- Normalized recurrence is defined at b=0 by the same formula; only
the equality with an unnormalized physical family uses b>0 downstream. -/
def normalizedCoefficients (Q : ℕ → Col ι ν → Col ι κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ) :
    ℕ → List (Col ι ν)
  | 0 => [rankOne B 1]
  | k+1 =>
    let vs := normalizedCoefficients Q R L B m U b k
    (normalizedParts Q R L B m U b vs).2 :: vs

@[simp] theorem normalizedCoefficients_length (Q : ℕ → Col ι ν → Col ι κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ) (j : ℕ) :
    (normalizedCoefficients Q R L B m U b j).length=j+1 := by induction j <;> simp [normalizedCoefficients,*]

theorem normalizedCoefficients_eq_raw (P : ℕ → Col ι ν → Col ι κ)
    (scale : ∀ k a f,P k (a • f)=a • P k f) (R : Matrix ν κ ℂ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ) (j : ℕ) :
    normalizedCoefficients (normalizedOperator b P) R L B m U b j =
      normalizeHistory b (transportCoefficients P M L B m U j R) := by
  induction j with
  | zero => simp [normalizedCoefficients,transportCoefficients,normalizeHistory]
  | succ j ih =>
    let vs := transportCoefficients P M L B m U j R
    have pos : 0<vs.length := by simp [vs]
    simp only [normalizedCoefficients,transportCoefficients,normalizeHistory,ih,
      (normalizedParts_eq_raw P scale R M L B m U b vs pos).2]


section MaterialOperations

private theorem envelopeRow_scale (m : ℝ) (H : Matrix ι ι ℂ) (i : ι) (a : ℂ) (f : Pol ι) :
    envelopeRow m H i (a • f)=a • envelopeRow m H i f := by
  simp only [envelopeRow,smul_eq_C_mul,pderiv_C_mul]
  ring

/-- Scalar linearity for exactly the original three matrix groups,
including the unweighted lower-order covariant derivative. -/
theorem stressOperators_scale (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (car conn : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (dir : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ) (k : ℕ) (a : ℂ) (f : Col ι ν) :
    stressOperators m H z car conn dir k (a • f)=a • stressOperators m H z car conn dir k f := by
  have dAns (i : ι) : (fun j => pderiv i ((a • f) j))=a • (fun j => pderiv i (f j)) := by
    funext j
    simp only [Pi.smul_apply,smul_eq_C_mul,pderiv_C_mul]
  have eAns (i : ι) :
      (fun j => envelopeRow m H i ((a • f) j))=a • (fun j => envelopeRow m H i (f j)) :=
    funext fun j => envelopeRow_scale .. 
  match k with
  | 0 => exact polyApply_scale .. 
  | 1 =>
    simp only [stressOperators,firstStress,polyApply_scale,dAns,Finset.smul_sum,smul_add,smul_comm a]
  | k+2 =>
    simp only [stressOperators,higherStress,polyApply_scale,eAns,Finset.smul_sum,smul_add]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}

def SmoothColumnOn (Ω : Set Z) (f : Z → Col ι ν) : Prop :=
  ∀ i,SmoothCoefficientsOn Ω (fun z => f z i)

private theorem smoothCol_zero : SmoothColumnOn (ι:=ι) (ν:=ν) Ω (fun _ => 0) :=
  fun _ => SmoothCoefficientsOn.const 0

private theorem smoothCol_add {f g : Z → Col ι ν} (hf : SmoothColumnOn Ω f) (hg : SmoothColumnOn Ω g) :
    SmoothColumnOn Ω (fun z => f z+g z) := fun i => (hf i).add (hg i)

private theorem smoothCol_neg {f : Z → Col ι ν} (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => -f z) := by
  intro i e
  simp only [Pi.neg_apply,coeff_neg]
  exact (hf i e).neg

private theorem smoothCol_scale {f : Z → Col ι ν} (hf : SmoothColumnOn Ω f) {a : Z → ℂ}
    (ha : ContDiffOn ℝ ∞ a Ω) : SmoothColumnOn Ω (fun z => a z • f z) :=
  fun i => SmoothCoefficientsOn.scale ha (hf i)

private theorem smoothCol_matrix {M : Z → Matrix κ ν ℂ} (hm : ∀ r i,ContDiffOn ℝ ∞ (fun z => M z r i) Ω)
    {f : Z → Col ι ν} (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => polyApply (constMatrix (M z)) (f z)) := by
  intro a
  apply SmoothCoefficientsOn.sum
  intro i hi
  simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hm a i) (hf i)

private theorem smoothCol_rankOne {v : Z → ν → ℂ} (hv : ∀ i,ContDiffOn ℝ ∞ (fun z => v z i) Ω)
    {r : Z → Pol ι} (hr : SmoothCoefficientsOn Ω r) :
    SmoothColumnOn Ω (fun z => rankOne (v z) (r z)) := by
  intro i
  simpa only [rankOne,smul_eq_C_mul] using SmoothCoefficientsOn.scale (hv i) hr

private theorem smoothCol_diagonal {Q : Z → ℕ → Col ι ν → Col ι κ}
    (vs : List (Z → Col ι ν)) (rows : ∀ f ∈ vs,SmoothColumnOn Ω f) (s : ℕ)
    (act : ∀ k,s≤k → k<s+vs.length → ∀ f,SmoothColumnOn Ω f → SmoothColumnOn Ω (fun z => Q z k (f z))) :
    SmoothColumnOn Ω (fun z => coefficientRow (Q z) s (vs.map (fun f => f z))) := by
  induction vs generalizing s with
  | nil => exact smoothCol_zero
  | cons f vs ih =>
    exact smoothCol_add (act s le_rfl (by simp) f (rows f (by simp)))
      (ih (fun g hg => rows g (by simp [hg])) (s+1)
        (fun k hlo hup => act k (by omega) (by simp only [List.length_cons]; omega)))

/-- Keep each stage as a function on the normalized material space.
Evaluation is a map over the finite list. A single material parameter
selects all of its coefficients and both null directions at once. -/
def materialCoefficients (Q : Z → ℕ → Col ι ν → Col ι κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix ι (Fin 2) ℂ) (b : Z → ℂ) :
    ℕ → List (Z → Col ι ν)
  | 0 => [fun z => rankOne (B z) 1]
  | k+1 =>
    let vs := materialCoefficients Q R L B m U b k
    (fun z => (normalizedParts (Q z) (R z) (L z) (B z) m (U z) (b z) (vs.map (fun f => f z))).2)::vs

@[simp] theorem materialCoefficients_length (Q : Z → ℕ → Col ι ν → Col ι κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix ι (Fin 2) ℂ) (b : Z → ℂ) (j : ℕ) :
    (materialCoefficients Q R L B m U b j).length=j+1 := by induction j <;> simp [materialCoefficients,*]

theorem materialCoefficients_eval (Q : Z → ℕ → Col ι ν → Col ι κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix ι (Fin 2) ℂ) (b : Z → ℂ)
    (j : ℕ) (z : Z) :
    (materialCoefficients Q R L B m U b j).map (fun f => f z) =
      normalizedCoefficients (Q z) (R z) (L z) (B z) m (U z) (b z) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [materialCoefficients,List.map_cons,ih,normalizedCoefficients]

/-- Normalized coefficients of the same finite solve are smooth through
b=0 whenever the positive-order material data have smooth normalized
entries. The independent fixed pivot can be supplied by pivotComplement.
The compact angular reserve is imposed at the single largest degree. -/
theorem materialCoefficients_smooth (S : ℕ) (Q : Z → ℕ → Col ι ν → Col ι κ)
    (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (hm : 0<m)
    (U : Z → Matrix ι (Fin 2) ℂ) (b : Z → ℂ)
    (hQ : ∀ k,0<k → k≤S+1 → ∀ f,SmoothColumnOn Ω f → SmoothColumnOn Ω (fun z => Q z k (f z)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) Ω) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) Ω) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ Ω,∀ u ≤ 3*S+Fintype.card ι,∀ v ≤ 3*S+Fintype.card ι,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∀ j ≤ S,∀ f ∈ materialCoefficients Q R L B m U b j,SmoothColumnOn Ω f := by
  intro j
  induction j with
  | zero =>
    intro _ f hf
    simp only [materialCoefficients,List.mem_singleton] at hf
    subst f
    exact smoothCol_rankOne hB (SmoothCoefficientsOn.const 1)
  | succ j ih =>
    intro hj f hf
    let vs := materialCoefficients Q R L B m U b j
    have old := ih (show j≤S by omega)
    have len : vs.length=j+1 := materialCoefficients_length ..
    let image := fun z => -polyApply (constMatrix (R z)) (coefficientRow (Q z) 1 (vs.map (fun f => f z)))
    have hi : SmoothColumnOn Ω image := smoothCol_neg (smoothCol_matrix hR (smoothCol_diagonal vs old 1 (fun k lo hi => hQ k (by omega) (by rw [len] at hi; omega))))
    let g := fun z => -polyApply (constMatrix (L z))
      (b z • Q z 1 (image z)+coefficientRow (Q z) 2 (vs.map (fun f => f z)))
    have hg : SmoothColumnOn Ω g :=
      smoothCol_neg (smoothCol_matrix hL (smoothCol_add (smoothCol_scale (hQ 1 (by decide) (by omega) image hi) hb)
        (smoothCol_diagonal vs old 2 (fun k lo hi => hQ k (by omega) (by rw [len] at hi; omega)))))
    have pair := transportPair_smooth (3*vs.length-2) m hm hU pos (fun z hz u hu v hv =>
      reserve z hz u (by rw [len] at hu; omega) v (by rw [len] at hv; omega))
      (fun z => g z 0) (fun z => g z 1) (hg 0) (hg 1)
    rcases List.mem_cons.mp hf with eq|tail
    · subst f
      simp only [normalizedParts,List.length_map]
      exact smoothCol_add (smoothCol_scale hi hb) (smoothCol_add (smoothCol_rankOne hB pair.1)
        (smoothCol_rankOne (fun i => Complex.conjCLE.contDiff.comp_contDiffOn (hB i)) pair.2))
    · exact old f tail

end MaterialOperations

section ObserverTails
local notation "X₀" => EuclideanSpace ℝ ι

/-- Entry remainders are kept at their own orders. The connection part
at order zero and the directional part at order zero are full observer
values, since no Taylor term of either part has yet been subtracted. -/
def matrixTail (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (d : ℝ) (k : ℕ) : Matrix κ ν ℂ :=
  fun a j => observedTail (d:ℂ) (fun _ : Unit => q (z+(d*(Real.sqrt (2*m))⁻¹) • x) a j)
    (fun l _ => eval (fun i => (x i:ℂ)) (matrixTaylor m q z l a j)) k ()

private theorem matrixTail_recur (m d : ℝ) (hd : d≠0) (q : X₀ → Matrix κ ν ℂ) (z x : X₀)
    (k : ℕ) (a : κ) (j : ν) :
    matrixTail m q z x d k a j=eval (fun i => (x i:ℂ)) (matrixTaylor m q z k a j)+
      (d:ℂ)*matrixTail m q z x d (k+1) a j :=
  observedTail_step (d:ℂ) (Complex.ofReal_ne_zero.mpr hd) _ _ k ()

private theorem matrixTail_zero (m d : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) :
    matrixTail m q z x d 0 = q (z+(d*(Real.sqrt (2*m))⁻¹) • x) := by
  ext
  simp only [matrixTail,observedTail,pow_zero,inv_one,Finset.range_zero,Finset.sum_empty,sub_zero,one_mul]

theorem matrixTail_price (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (a : κ) (j : ν)
    (d b : {r:ℝ // 0<r}) (k beta : ℕ) (C₀ : ℝ) :
    let v := (Real.sqrt (2*m))⁻¹ • x
    (∀ t ∈ Icc (0:ℝ) 1,ContDiffAt ℝ (k+1) (fun y => q y a j) (z+t • ((d:ℝ) • v))) →
    (∀ t ∈ Icc (0:ℝ) 1,(b:ℝ)^beta*‖iteratedFDeriv ℝ (k+1) (fun y => q y a j)
      (z+t • ((d:ℝ) • v))‖ ≤ C₀) →
    (b:ℝ)^beta * ‖matrixTail m q z x d (k+1) a j‖ ≤ C₀*‖v‖^(k+1)/(k.factorial:ℝ) := by
  intro v reg fee
  simpa only [matrixTail,observedTail,smul_smul,v] using
    divided_matrix_entry_price m q z x a j d b k beta C₀ reg fee

/-- Scalar multiplication or a finite observation of the matrix tail
commutes with its recursion. -/
private theorem matrixTail_mulVec (m d : ℝ) (hd : d≠0) (q : X₀ → Matrix κ ν ℂ)
    (z x : X₀) (k : ℕ) (f : Col ι ν) (a : κ) :
    let y := fun i => (x i:ℂ)
    (matrixTail m q z x d k *ᵥ (fun j => eval y (f j))) a =
      eval y (polyApply (matrixTaylor m q z k) f a)+
        (d:ℂ)*(matrixTail m q z x d (k+1) *ᵥ (fun j => eval y (f j))) a := by
  intro y
  simp only [polyApply,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrixTail_recur m d hd q z x k]
  ring

private theorem zeroTaylor_eval (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (a : κ) (j : ν) :
    eval (fun i => (x i:ℂ)) (matrixTaylor m q z 0 a j)=q z a j := by
  rw [matrixTaylor_eval,rayCoefficient,iteratedFDeriv_zero_apply]
  norm_num

private theorem oneTaylor_eval (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (a : κ) (j : ν) :
    eval (fun i => (x i:ℂ)) (matrixTaylor m q z 1 a j) =
      ∑ i, ((Real.sqrt (2*m):ℂ)⁻¹*(x i:ℂ))*
        fderiv ℝ (fun y => q y a j) z (EuclideanSpace.basisFun ι ℝ i) := by
  rw [matrixTaylor_eval,rayCoefficient,iteratedFDeriv_one_apply]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,map_smul,Complex.real_smul,
    Complex.ofReal_inv]
  let D := fderiv ℝ (fun y => q y a j) z
  have expansion : x=∑ i,x i • EuclideanSpace.basisFun ι ℝ i := ((EuclideanSpace.basisFun ι ℝ).sum_repr x).symm
  have applied : D x=∑ i,(x i:ℂ)*D (EuclideanSpace.basisFun ι ℝ i) := by
    conv_lhs => rw [expansion]
    simp only [map_sum,map_smul,Complex.real_smul]
  change _*D x=_
  rw [applied,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Expand the true first operator on an arbitrary polynomial column.
The two carrier derivatives are never tested solely on the vacuum B. -/
private theorem firstStress_observer (m : ℝ) (H : Matrix ι ι ℂ) (z x : X₀)
    (car : X₀ → Matrix κ ν ℂ) (dir : ι → X₀ → Matrix κ ν ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z) (f : Col ι ν) (a : κ) :
    let y := fun i => (x i:ℂ)
    let T := fun i a j => fderiv ℝ (fun y => car y a j) z (EuclideanSpace.basisFun ι ℝ i)
    eval y (firstStress m T (fun i => dir i z) H f a) =
      eval y (polyApply (matrixTaylor m (fun p => Complex.I • car p) z 1) f a) +
      ∑ i,eval y (polyApply (matrixTaylor m (dir i) z 0) (fun j => envelopeRow m H i (f j)) a) := by
  intro y T
  let t : ℂ := Real.sqrt (2*m)
  let v := fun j => eval y (f j)
  let dv := fun i j => eval y (pderiv i (f j))
  let A := fun i j => dir i z a j
  have cI (j : ν) : fderiv ℝ (fun p => (Complex.I • car p) a j) z =
      Complex.I • fderiv ℝ (fun p => car p a j) z := (reg a j).hasFDerivAt.const_smul Complex.I |>.fderiv
  have carrierTerm :
      (∑ i,(Complex.I*t⁻¹*y i)*(∑ j,T i a j*v j)) =
        ∑ j,(∑ i,(t⁻¹*y i)*(Complex.I*T i a j))*v j := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have chirpTerm :
      (∑ i,(Complex.I*t⁻¹*y i)*(∑ j,(∑ l,H l i*A l j)*v j)) =
        ∑ l,∑ j,A l j*((Complex.I*t⁻¹)*(∑ i,H l i*y i)*v j) := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ j,∑ i,∑ l, (Complex.I*t⁻¹*y i)*(H l i*A l j*v j) := Finset.sum_comm
      _ = ∑ j,∑ l,∑ i, (Complex.I*t⁻¹*y i)*(H l i*A l j*v j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by ring
  have derivativeTerm :
      (∑ i,t*(∑ j,A i j*dv i j)) = ∑ i,∑ j,A i j*(t*dv i j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [firstStress,drift,polyApply,constMatrix,envelopeRow,linearPhaseRow,
    Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.mulVec,dotProduct,Finset.sum_apply,map_add,map_mul,map_sum,eval_C,eval_X,
    oneTaylor_eval,zeroTaylor_eval,smul_eq_mul,cI,ContinuousLinearMap.smul_apply]
  change (∑ i,(Complex.I*t⁻¹*y i)*(∑ j,(T i a j+(∑ l,H l i*A l j))*v j))+
    (∑ i,t*(∑ j,A i j*dv i j)) = _+
    (∑ i,∑ j,A i j*(t*dv i j + (Complex.I*t⁻¹)*(∑ l,H i l*y l)*v j))
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  rw [carrierTerm,chirpTerm,derivativeTerm]
  abel

/-- The matrix tails after multiplying the amplitude by d and the
connection by d², with the low orders treated explicitly. -/
def shiftedRemainder (d : ℂ) (a v g : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0 + d*v 0 + d^2*g 0
  | 1 => a 1 + v 0 + d*g 0
  | k+2 => a (k+2) + v (k+1) + g k

def shiftedCoefficient (a v g : ℕ → ℂ) : ℕ → ℂ
  | 0 => a 0
  | 1 => a 1+v 0
  | k+2 => a (k+2)+v (k+1)+g k

private theorem shiftedRemainder_step (d : ℂ) (a v g ca cv cg : ℕ → ℂ)
    (ha : ∀ k,a k=ca k+d*a (k+1)) (hv : ∀ k,v k=cv k+d*v (k+1))
    (hg : ∀ k,g k=cg k+d*g (k+1)) (k : ℕ) :
    shiftedRemainder d a v g k=shiftedCoefficient ca cv cg k+d*shiftedRemainder d a v g (k+1) := by
  match k with
  | 0 => simp only [shiftedRemainder,shiftedCoefficient]; linear_combination ha 0
  | 1 => simp only [shiftedRemainder,shiftedCoefficient]; linear_combination ha 1 + hv 0
  | k+2 =>
    simp only [shiftedRemainder,shiftedCoefficient]
    linear_combination ha (k+2)+hv (k+1)+hg k

/-- Identify every divided remainder of the actual observed row with
the three separately measurable matrix remainders. The three orders are
k, k−1 and k−2; they are not replaced by an unspecified remainder field. -/
theorem observedTail_three_matrices (m : ℝ) (d : {r:ℝ // 0<r}) (H : Matrix ι ι ℂ) (z x : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : ι → X₀ → Matrix κ ν ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z) (a : κ) (f : Col ι ν) :
    let y := fun i => (x i:ℂ)
    let v := fun j => eval y (f j)
    let e := fun i j => envelopeRow m H i (f j)
    let A := fun k => (matrixTail m (fun p => Complex.I • car p) z x d k *ᵥ v) a
    let D := fun k => ∑ i,(matrixTail m (dir i) z x d k *ᵥ (fun j => eval y (e i j))) a
    let G := fun k => (matrixTail m conn z x d k *ᵥ v) a
    let P := stressOperators m H z car conn dir
    let q := fun f => observedStress m d H z x car conn dir f a
    ∀ k,observedTail ((d:ℝ):ℂ) q (fun k f => eval y (P k f a)) k f =
      shiftedRemainder ((d:ℝ):ℂ) A D G k := by
  intro y v e A D G P q
  let ca := fun k => eval y (polyApply (matrixTaylor m (fun p => Complex.I • car p) z k) f a)
  let cv := fun k => ∑ i,eval y (polyApply (matrixTaylor m (dir i) z k) (e i) a)
  let cg := fun k => eval y (polyApply (matrixTaylor m conn z k) f a)
  let delta : ℂ := (d:ℝ)
  have ha k : A k=ca k+delta*A (k+1) := matrixTail_mulVec m d d.property.ne' _ z x k f a
  have hv k : D k=cv k+delta*D (k+1) := by
    have detail := fun i => matrixTail_mulVec m d d.property.ne' (dir i) z x k (e i) a
    simpa only [D,cv,delta,← Finset.sum_add_distrib,Finset.mul_sum] using
      Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => detail i)
  have hg k : G k=cg k+delta*G (k+1) := matrixTail_mulVec m d d.property.ne' conn z x k f a
  have coeff (k : ℕ) : eval y (P k f a)=shiftedCoefficient ca cv cg k := by
    match k with
    | 0 => simp only [P,stressOperators,shiftedCoefficient,ca,polyApply,constMatrix,Matrix.mulVec,dotProduct,
        map_sum,map_mul,eval_C,zeroTaylor_eval]
    | 1 => exact firstStress_observer m H z x car dir reg f a
    | k+2 => simp only [P,stressOperators,higherStress,shiftedCoefficient,ca,cv,cg,e,
        Pi.add_apply,Finset.sum_apply,map_add,map_sum]
  have zero : q f=shiftedRemainder delta A D G 0 := by
    simp only [q,observedStress,shiftedRemainder,A,D,G,matrixTail_zero,Matrix.smul_mulVec,
      Pi.smul_apply,smul_eq_mul,y,v,e,delta]
  intro k
  induction k with
  | zero => simpa only [observedTail,pow_zero,inv_one,Finset.range_zero,Finset.sum_empty,sub_zero,one_mul] using zero
  | succ k ih =>
    have lhs := observedTail_step delta (Complex.ofReal_ne_zero.mpr d.property.ne') q
      (fun k f => eval y (P k f a)) k f
    have rhs := shiftedRemainder_step delta A D G ca cv cg ha hv hg k
    rw [ih,coeff,rhs] at lhs
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr d.property.ne') (add_left_cancel lhs)).symm


/-- Raw segment data for one matrix, at exactly one derivative order.
The centered polynomial or final residual does not occur in this input. -/
def SegmentMatrixPrice (q : X₀ → Matrix κ ν ℂ) (z v : X₀) (d b : ℝ) (k beta : ℕ) (cost : ℝ) : Prop :=
  ∀ a j,∀ t ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ k (fun y => q y a j) (z+t • (d • v)) ∧
      b^beta*‖iteratedFDeriv ℝ k (fun y => q y a j) (z+t • (d • v))‖ ≤ cost

theorem matrixTail_of_segment (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (d b : {r:ℝ // 0<r})
    (k beta : ℕ) (cost : ℝ) (hc : 0≤cost)
    (raw : SegmentMatrixPrice q z ((Real.sqrt (2*m))⁻¹ • x) d b k beta cost) (a : κ) (j : ν) :
    (b:ℝ)^beta*‖matrixTail m q z x d k a j‖ ≤ cost*(1+‖(Real.sqrt (2*m))⁻¹ • x‖)^k := by
  let v := (Real.sqrt (2*m))⁻¹ • x
  cases k with
  | zero =>
    have atx := (raw a j 1 (by simp)).2
    simpa only [one_smul,norm_iteratedFDeriv_zero,matrixTail_zero,pow_zero,mul_one,smul_smul,v] using atx
  | succ k =>
    have bound := matrixTail_price m q z x a j d b k beta cost
      (fun t ht => (raw a j t ht).1) (fun t ht => (raw a j t ht).2)
    have den : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    exact bound.trans ((div_le_self (mul_nonneg hc (pow_nonneg (norm_nonneg _) _)) den).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) hc))

/-- A sum over actual matrix entries and the actual polynomial column,
with the two distinct buffer powers on their respective factors. -/
private theorem priced_mulVec (q : Matrix κ ν ℂ) (f : ν → ℂ) (a : κ) (u v C F : ℝ)
    (hu : 0≤u) (hv : 0≤v) (hc : 0≤C)
    (mat : ∀ j,u*‖q a j‖ ≤ C) (vec : ∀ j,v*‖f j‖ ≤ F) :
    (u*v)*‖(q*ᵥf) a‖ ≤ (Fintype.card ν:ℝ)*(C*F) := calc
  _ ≤ (u*v)*∑ j,‖q a j*f j‖ :=
    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hu hv)
  _ = ∑ j,(u*‖q a j‖)*(v*‖f j‖) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul]; ring
  _ ≤ ∑ _ : ν,C*F := Finset.sum_le_sum fun j _ =>
    mul_le_mul (mat j) (vec j) (mul_nonneg hv (norm_nonneg _)) hc
  _ = _ := by simp

/-- Physical prices for all three pieces of one divided tail.  At
s=0 the direction matrix is a value and the dΓ term is paid using
d≤b and the raw bΓ price. At s≥1 all three terms carry bˢ. -/
theorem observedTail_native_bound (m : ℝ) (d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b)
    (H : Matrix ι ι ℂ) (z x : X₀) (car conn : X₀ → Matrix κ ν ℂ) (dir : ι → X₀ → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (s j : ℕ) (C₀ F : ℝ) (hc : 0≤C₀) (hf : 0≤F) (f : Col ι ν) :
    let Y := (Real.sqrt (2*m))⁻¹ • x
    let y := fun i => (x i:ℂ)
    let radius := 1+‖Y‖
    SegmentMatrixPrice (fun p => Complex.I • car p) z Y d b (s+1) s C₀ →
    (∀ i,SegmentMatrixPrice (dir i) z Y d b s s C₀) →
    SegmentMatrixPrice conn z Y d b (s-1) (max 1 s) C₀ →
    (∀ l,(b:ℝ)^j*‖eval y (f l)‖ ≤ F) →
    (∀ i l,(b:ℝ)^j*‖eval y (envelopeRow m H i (f l))‖ ≤ F) →
    ∀ a,let q := fun f => observedStress m d H z x car conn dir f a
        let P := stressOperators m H z car conn dir
        (b:ℝ)^(s+j)*‖observedTail ((d:ℝ):ℂ) q (fun k f => eval y (P k f a)) (s+1) f‖ ≤
          (((Fintype.card ι:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*radius^(s+1)*F) := by
  intro Y y radius principal dirs gamma fprice eprice a q P
  have r1 : 1≤radius := by dsimp [radius]; linarith [norm_nonneg Y]
  have rp : 0≤radius := zero_le_one.trans r1
  let U := C₀*radius^(s+1)
  let value := (Fintype.card ν:ℝ)*(U*F)
  have priceU : 0≤U := mul_nonneg hc (pow_nonneg rp _)
  have boost {k : ℕ} (hk : k≤s+1) : C₀*radius^k ≤ U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 hk) hc
  have estimate (T : X₀ → Matrix κ ν ℂ) (r beta : ℕ) (order : r≤s+1)
      (raw : SegmentMatrixPrice T z Y d b r beta C₀) (v : ν → ℂ) (fee : ∀ l,(b:ℝ)^j*‖v l‖≤F) :
      (b:ℝ)^(beta+j)*‖(matrixTail m T z x d r *ᵥ v) a‖ ≤ value := by
    rw [pow_add]
    exact priced_mulVec _ v a _ _ U F (pow_nonneg b.property.le _) (pow_nonneg b.property.le _) priceU
      (fun l => (matrixTail_of_segment m T z x d b r beta C₀ hc raw a l).trans (boost order)) fee
  let v := fun l => eval y (f l)
  let ve := fun i l => eval y (envelopeRow m H i (f l))
  let A := fun k => (matrixTail m (fun p => Complex.I • car p) z x d k *ᵥ v) a
  let D := fun k => ∑ i,(matrixTail m (dir i) z x d k *ᵥ ve i) a
  let G := fun k => (matrixTail m conn z x d k *ᵥ v) a
  have hA : (b:ℝ)^(s+j)*‖A (s+1)‖≤value := estimate _ _ _ le_rfl principal v fprice
  have hD : (b:ℝ)^(s+j)*‖D s‖≤(Fintype.card ι:ℝ)*value := calc
    _ ≤ (b:ℝ)^(s+j)*∑ i,‖(matrixTail m (dir i) z x d s *ᵥ ve i) a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg b.property.le _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => estimate (dir i) _ _ (by omega) (dirs i) (ve i) (eprice i))
  have hG : (b:ℝ)^(max 1 s+j)*‖G (s-1)‖≤value := estimate _ _ _ (by omega) gamma v fprice
  have identity := observedTail_three_matrices m d H z x car conn dir regular a f (s+1)
  rw [identity]
  change (b:ℝ)^(s+j)*‖shiftedRemainder ((d:ℝ):ℂ) A D G (s+1)‖ ≤ _
  let g := if s=0 then ((d:ℝ):ℂ)*G 0 else G (s-1)
  have shift : shiftedRemainder ((d:ℝ):ℂ) A D G (s+1)=A (s+1)+D s+g := by
    cases s <;> simp [g,shiftedRemainder]
  have eg : (b:ℝ)^(s+j)*‖g‖≤value := by
    by_cases h : s=0
    · subst s
      simp only [g,if_pos rfl,Nat.zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos d.property]
      simp only [max_eq_left (Nat.zero_le 1),Nat.zero_sub,pow_add,pow_one] at hG
      calc
        _ ≤ (b:ℝ)^j*((b:ℝ)*‖G 0‖) := by gcongr
        _ = ((b:ℝ)*(b:ℝ)^j)*‖G 0‖ := by ring
        _ ≤ _ := hG
    · simpa only [g,if_neg h,max_eq_right (Nat.one_le_iff_ne_zero.mpr h)] using hG
  have triangle : ‖A (s+1)+D s+g‖ ≤ ‖A (s+1)‖+‖D s‖+‖g‖ :=
    (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  rw [shift]
  calc
    _ ≤ (b:ℝ)^(s+j)*(‖A (s+1)‖+‖D s‖+‖g‖) := mul_le_mul_of_nonneg_left triangle (pow_nonneg b.property.le _)
    _ ≤ value+(Fintype.card ι:ℝ)*value+value := by simpa only [mul_add] using add_le_add (add_le_add hA hD) eg
    _ = _ := by dsimp only [value,U]; ring

end ObserverTails

section CompactColumnPrice

/-- A single monomial bound valid on all of the normalized Gaussian
space. Its exponent is the total degree, without any dependence on the
number of directions in the monomial. -/
theorem polynomial_box_price (D : ℕ) (f : Pol ι) (degree : f.totalDegree≤D) (fee : ℝ) (hfee : 0≤fee)
    (coeff : ∀ v : ι → Fin (D+1),‖f.coeff (CriticalEmbedding.Endpoint.boundedMomentExponent D v)‖≤fee)
    (x : EuclideanSpace ℝ ι) :
    ‖eval (fun i => (x i:ℂ)) f‖ ≤ (Fintype.card (ι → Fin (D+1)):ℝ)*fee*(1+‖x‖)^D := by
  let box := (Finset.univ : Finset (ι → Fin (D+1))).image (CriticalEmbedding.Endpoint.boundedMomentExponent D)
  have label (e : ι →₀ ℕ) (he : e ∈ f.support) :
      ∃ v : ι → Fin (D+1),CriticalEmbedding.Endpoint.boundedMomentExponent D v = e := by
    let v (i : ι) : Fin (D+1) := ⟨e i,Nat.lt_succ_of_le ((monomial_le_degreeOf i he).trans
      ((degreeOf_le_totalDegree f i).trans degree))⟩
    exact ⟨v,Finsupp.ext fun i => CriticalEmbedding.Endpoint.boundedMomentExponent_apply D v i⟩
  have card : f.support.card ≤ Fintype.card (ι → Fin (D+1)) := by
    apply (Finset.card_le_card (show f.support ⊆ box from ?_)).trans
    · exact Finset.card_image_le.trans_eq Finset.card_univ
    · intro e he
      obtain ⟨v,hv⟩ := label e he
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩
  have P : 1≤1+‖x‖ := by linarith [norm_nonneg x]
  have term (e : ι →₀ ℕ) (he : e ∈ f.support) :
      ‖f.coeff e*∏ i,(x i:ℂ)^e i‖ ≤ fee*(1+‖x‖)^D := by
    obtain ⟨v,hv⟩ := label e he
    rw [norm_mul,norm_prod]
    apply mul_le_mul (hv ▸ coeff v) _ (Finset.prod_nonneg (fun i _ => norm_nonneg _)) hfee
    have deg : (∑ i,e i) ≤ D := by
      have bound := (le_totalDegree he).trans degree
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at bound
    calc
      _ ≤ ∏ i,(1+‖x‖)^e i := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_pow,Complex.norm_real]
        exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le x i).trans (by linarith)) _)
      _ = (1+‖x‖)^(∑ i,e i) := (Finset.prod_pow_eq_pow_sum ..)
      _ ≤ _ := pow_le_pow_right₀ P deg
  rw [eval_eq']
  calc
    _ ≤ ∑ e ∈ f.support,‖f.coeff e*∏ i,(x i:ℂ)^e i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ f.support,fee*(1+‖x‖)^D := Finset.sum_le_sum term
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [← mul_assoc]
      gcongr
      exact_mod_cast card

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}

/-- Pointwise spatial evaluation can grow polynomially in x, but its
price was selected over a compact material set, not over physical
observers or late widths. The same finite table pays the coordinate
Christoffel-envelope derivatives appearing in the differential row. -/
theorem compact_polynomial_column_price (K : Set Z) (compact : IsCompact K)
    (data : List (Z → Col ι ν)) (H : Z → Matrix ι ι ℂ) (m : ℝ) (D : ℕ)
    (smooth : ∀ f ∈ data,SmoothColumnOn K f)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) :
    ∃ C : ℝ,0≤C ∧ ∀ f ∈ data,∀ z ∈ K,RowDegree D (f z) → ∀ x : EuclideanSpace ℝ ι,∀ j,
      ‖eval (fun i => (x i:ℂ)) (f z j)‖ ≤ C*(1+‖x‖)^(D+1) ∧
      ∀ t,‖eval (fun i => (x i:ℂ)) (envelopeRow m (H z) t (f z j))‖ ≤ C*(1+‖x‖)^(D+1) := by
  classical
  let raw (f : Z → Col ι ν) (a : Option ι) (j : ν) (z : Z) := match a with
    | none => f z j
    | some i => envelopeRow m (H z) i (f z j)
  have reg (f : Z → Col ι ν) (hf : f ∈ data) (a : Option ι) (j : ν) :
      SmoothCoefficientsOn K (raw f a j) := by
    cases a with
    | none => exact smooth f hf j
    | some i =>
      have linear : SmoothCoefficientsOn K (fun z => linearPhaseRow (H z i)) := by
        apply SmoothCoefficientsOn.sum
        intro t _
        simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hH i t) (SmoothCoefficientsOn.const (X t : Pol ι))
      have frow := smooth f hf j
      exact ((SmoothCoefficientsOn.const (C (Real.sqrt (2*m):ℂ))).mul (frow.partialDerivative i)).add
        (((SmoothCoefficientsOn.const (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹))).mul linear).mul frow)
  let idx := Fin data.length × Option ι × ν × (ι → Fin (D+2))
  let fee (t : idx) (z : Z) :=
    ‖(raw data[t.1] t.2.1 t.2.2.1 z).coeff (CriticalEmbedding.Endpoint.boundedMomentExponent (D+1) t.2.2.2)‖
  have bounded (t : idx) : ∃ C : ℝ,∀ z ∈ K,fee t z≤C := by
    obtain ⟨C,hC⟩ := compact.bddAbove_image ((reg data[t.1] (List.getElem_mem ..) _ _ _).continuousOn.norm)
    exact ⟨C,fun z hz => hC ⟨z,hz,rfl⟩⟩
  choose C hC using bounded
  let A := ∑ t : idx,max 0 (C t)
  have pos : 0≤A := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have cap (t : idx) (z : Z) (hz : z ∈ K) : fee t z ≤ A := (hC t z hz).trans
    ((le_max_right _ _).trans (Finset.single_le_sum (f:=fun t => max 0 (C t)) (fun _ _ => le_max_left ..) (Finset.mem_univ t)))
  refine ⟨(Fintype.card (ι → Fin (D+2)):ℝ)*A,mul_nonneg (Nat.cast_nonneg _) pos,?_⟩
  intro f hf z hz degree x j
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hf
  let p : Fin data.length := ⟨i,hi⟩
  have h (a : Option ι) (hd : (raw f a j z).totalDegree≤D+1) :=
    polynomial_box_price (D+1) (raw f a j z) hd A pos (fun v => by
      simpa only [p,eq,fee] using cap (p,a,j,v) z hz) x
  exact ⟨h none ((degree j).trans (Nat.le_succ _)),
    fun t => h (some t) (envelopeRow_degree m (H z) t (degree j))⟩

end CompactColumnPrice

section SumOverCoefficients
local notation "X₀" => EuclideanSpace ℝ ι

/-- Sum the true row after the preceding coefficient cancellations.
The inputs are prices for the raw three matrix groups on the actual
segment and for the normalized polynomial amplitudes. No estimate on a
combined Taylor remainder or on a final projected strain is an input. -/
theorem finite_observer_stress_price (S : ℕ) (m : ℝ) (H : Matrix ι ι ℂ) (z x : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : ι → X₀ → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b) (w : {r:ℝ // 0≤r})
    (C₀ F : ℝ) (hc : 0≤C₀) (hf : 0≤F) (vs : List (Col ι ν)) (len : vs.length=S+1) :
    let P := stressOperators m H z car conn dir
    let Y := (Real.sqrt (2*m))⁻¹ • x
    let y := fun i => (x i:ℂ)
    CoefficientsVanish P vs →
    (∀ s ≤ S,SegmentMatrixPrice (fun p => Complex.I • car p) z Y d b (s+1) s C₀) →
    (∀ s ≤ S,∀ i,SegmentMatrixPrice (dir i) z Y d b s s C₀) →
    (∀ s ≤ S,SegmentMatrixPrice conn z Y d b (s-1) (max 1 s) C₀) →
    (∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs,∀ j,‖eval y (f j)‖≤F ∧
      ∀ i,‖eval y (envelopeRow m H i (f j))‖≤F) →
    ∀ a,let q := fun f => observedStress m d H z x car conn dir f a
      ‖((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) q vs‖ ≤
      ((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*
        (((Fintype.card ι:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)) := by
  intro P Y y cancel carFee dirFee connFee amp a q
  let t : ℂ := (d:ℝ)
  let tails := observedTail t q (fun k f => eval y (P k f a))
  let cap := (((Fintype.card ι:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)
  have bound (xs : List (Col ι ν)) (s : ℕ) (hl : s+xs.length = S+1)
      (cost : ∀ f ∈ normalizeHistory ((b:ℝ):ℂ) xs,∀ j,‖eval y (f j)‖≤F ∧ ∀ i,‖eval y (envelopeRow m H i (f j))‖≤F) :
      (b:ℝ)^S*‖tailValue tails (s+1) xs‖ ≤ xs.length*cap := by
    induction xs generalizing s with
    | nil => simp [tailValue]
    | cons f rest ih =>
      have index : s+rest.length=S := by simp only [List.length_cons] at hl; omega
      have hs : s≤S := by omega
      let r : ℂ := ((b:ℝ):ℂ)^rest.length
      have fee := cost (r • f) (List.mem_cons_self ..)
      have abs : ‖r‖=(b:ℝ)^rest.length := by
        simp only [r,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos b.property]
      have lin (p : Pol ι) : ‖eval y (r • p)‖=(b:ℝ)^rest.length*‖eval y p‖ := by
        rw [smul_eq_C_mul,map_mul,eval_C,norm_mul,abs]
      have fp (j : ν) : (b:ℝ)^rest.length*‖eval y (f j)‖≤F := by
        simpa only [Pi.smul_apply,lin] using (fee j).1
      have ep (i : ι) (j : ν) : (b:ℝ)^rest.length*‖eval y (envelopeRow m H i (f j))‖≤F := by
        simpa only [Pi.smul_apply,envelopeRow_scale,lin] using (fee j).2 i
      have h := observedTail_native_bound m d b small H z x car conn dir regular s rest.length C₀ F hc hf f
        (carFee s hs) (dirFee s hs) (connFee s hs) fp ep a
      rw [index] at h
      have h' : (b:ℝ)^S*‖tails (s+1) f‖≤cap := h.trans (by
        dsimp only [cap,Y]
        gcongr <;> first | linarith [norm_nonneg ((Real.sqrt (2*m))⁻¹ • x)] | omega)
      have tail := ih (s+1) (by omega) (fun g hg => cost g (List.mem_cons_of_mem _ hg))
      rw [tailValue]
      calc
        _ ≤ (b:ℝ)^S*(‖tails (s+1) f‖+‖tailValue tails (s+1+1) rest‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg b.property.le _)
        _ ≤ cap+rest.length*cap := by rw [mul_add]; exact add_le_add h' tail
        _ = _ := by simp [Nat.cast_add]; ring
  have total := bound vs 0 (by omega) amp
  rw [len,Nat.cast_add,Nat.cast_one] at total
  have exactRow := observedStress_factor S m d.property b.property w H z x car conn dir vs len cancel a
  rw [exactRow]
  simp only [norm_mul,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg w.property,
    abs_of_pos d.property,abs_of_pos b.property]
  have pos : 0≤(w:ℝ)*((d:ℝ)/(b:ℝ))^S := by positivity
  apply mul_le_mul_of_nonneg_left _ pos
  change (b:ℝ)^S*(d:ℝ)*‖tailValue tails 1 vs‖ ≤ _
  calc
    _ = (d:ℝ)*((b:ℝ)^S*‖tailValue tails 1 vs‖) := by ring
    _ ≤ (d:ℝ)*((S+1)*cap) := mul_le_mul_of_nonneg_left total d.property.le
    _ = _ := by dsimp only [cap]; ring

end SumOverCoefficients

section PrepaidMaterial
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : Set Z}

/-- The finite inputs have the shapes of the three matrix groups of Pⱼ.
The first two arguments are the coefficients of the drift and derivative
in the first equation. The remaining tables are normalized Taylor matrices,
before applying them to any covector. -/
def materialStressOperator (m : ℝ) (H : Matrix ι ι ℂ) (drift₁ dir₁ : ι → Matrix κ ν ℂ)
    (a g : ℕ → Matrix κ ν (Pol ι)) (v : ℕ → ι → Matrix κ ν (Pol ι)) :
    ℕ → Col ι ν → Col ι κ
  | 0 => fun _ => 0
  | 1 => fun f =>
    let t : ℂ := Real.sqrt (2*m)
    (∑ i,(C (Complex.I*t⁻¹)*X i) • polyApply (constMatrix (drift₁ i)) f)+
      ∑ i,C t • polyApply (constMatrix (dir₁ i)) (fun j => pderiv i (f j))
  | s+2 => fun f => polyApply (a s) f+(∑ i,polyApply (v s i) (fun j => envelopeRow m H i (f j)))+polyApply (g s) f

/-- On every physical member of the table, the material operator is
the actual stress operator times its exact specified buffer power. -/
theorem materialStressOperator_physical (m : ℝ) (H : Matrix ι ι ℂ) (z : EuclideanSpace ℝ ι)
    (car conn : EuclideanSpace ℝ ι → Matrix κ ν ℂ) (dir : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ) (b : ℂ)
    (k : ℕ) (hk : 0<k) (f : Col ι ν) :
    let T := fun i a j => fderiv ℝ (fun y => car y a j) z (EuclideanSpace.basisFun ι ℝ i)
    let V := fun i => dir i z
    materialStressOperator m H (drift T V H) V
      (fun s => b^(s+1) • matrixTaylor m (fun y => Complex.I • car y) z (s+2))
      (fun s => b^(s+1) • matrixTaylor m conn z s)
      (fun s i => b^(s+1) • matrixTaylor m (dir i) z (s+1)) k f =
      normalizedOperator b (stressOperators m H z car conn dir) k f := by
  intro T V
  match k with
  | 0 => omega
  | 1 => simp only [normalizedOperator,Nat.sub_self,pow_zero,one_smul]; rfl
  | s+2 =>
    simp only [materialStressOperator,normalizedOperator,stressOperators,higherStress,
      Nat.add_sub_cancel,polyApply,Matrix.smul_mulVec,Finset.smul_sum,smul_add]

private theorem smoothCol_polyApply {A : Z → Matrix κ ν (Pol ι)}
    (hA : ∀ a i,SmoothCoefficientsOn K (fun z => A z a i))
    {f : Z → Col ι ν} (hf : SmoothColumnOn K f) :
    SmoothColumnOn K (fun z => polyApply (A z) (f z)) := by
  intro a
  exact SmoothCoefficientsOn.sum Finset.univ _ (fun i _ => (hA a i).mul (hf i))

theorem materialStressOperator_smooth (m : ℝ) (H : Z → Matrix ι ι ℂ)
    (D V : Z → ι → Matrix κ ν ℂ) (A G : Z → ℕ → Matrix κ ν (Pol ι))
    (T : Z → ℕ → ι → Matrix κ ν (Pol ι)) (N : ℕ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hD : ∀ i a j,ContDiffOn ℝ ∞ (fun z => D z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V z i a j) K)
    (hA : ∀ s,s+2≤N → ∀ a j,SmoothCoefficientsOn K (fun z => A z s a j))
    (hG : ∀ s,s+2≤N → ∀ a j,SmoothCoefficientsOn K (fun z => G z s a j))
    (hT : ∀ s,s+2≤N → ∀ i a j,SmoothCoefficientsOn K (fun z => T z s i a j))
    (k : ℕ) (hk : k≤N) (f : Z → Col ι ν) (hf : SmoothColumnOn K f) :
    SmoothColumnOn K (fun z => materialStressOperator m (H z) (D z) (V z) (A z) (G z) (T z) k (f z)) := by
  match k with
  | 0 => exact smoothCol_zero
  | 1 =>
    apply smoothCol_add
    · intro a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply SmoothCoefficientsOn.sum
      intro i _
      exact (SmoothCoefficientsOn.const _).mul (smoothCol_matrix (hD i) hf a)
    · intro a
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply SmoothCoefficientsOn.sum
      intro i _
      exact (SmoothCoefficientsOn.const _).mul (smoothCol_matrix (hV i) (fun j => (hf j).partialDerivative i) a)
  | s+2 =>
    apply smoothCol_add (smoothCol_add (smoothCol_polyApply (hA s hk) hf) _) (smoothCol_polyApply (hG s hk) hf)
    intro a
    simp only [Finset.sum_apply]
    apply SmoothCoefficientsOn.sum
    intro i _
    apply smoothCol_polyApply (hT s hk i) _ a
    intro j
    have row : SmoothCoefficientsOn K (fun z => linearPhaseRow (H z i)) := by
      apply SmoothCoefficientsOn.sum
      intro l _
      simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hH i l) (SmoothCoefficientsOn.const (X l : Pol ι))
    exact ((SmoothCoefficientsOn.const _).mul ((hf j).partialDerivative i)).add
      (((SmoothCoefficientsOn.const _).mul row).mul (hf j))

private theorem normalized_degree (xs : List (Col ι ν)) (grade : GradedCoefficients xs) (b : ℂ)
    (f : Col ι ν) (mem : f ∈ normalizeHistory b xs) : RowDegree (3*(xs.length-1)) f := by
  induction xs with
  | nil => simp [normalizeHistory] at mem
  | cons v vs ih =>
    obtain ⟨hd,ht⟩ := grade
    rcases List.mem_cons.mp mem with eq|tail
    · subst f
      intro j
      exact (totalDegree_smul_le _ _).trans (hd j)
    · exact rowDegree_mono (ih ht tail) (by simp only [List.length_cons]; omega)

/-- Purchase the amplitude of every normalized coefficient, and of its
full chirped first derivative, on the registered finite material menu.
At a site the chosen list is identified by evaluation, not estimated by
a new compactness constant after the width has been chosen. -/
theorem exists_compact_transport_amplitude (K : Set Z) (compact : IsCompact K) (S : ℕ)
    (Q : Z → ℕ → Col ι ν → Col ι κ) (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → ν → ℂ) (m : ℝ) (hm : 0<m) (U : Z → Matrix ι (Fin 2) ℂ)
    (b : Z → ℂ) (H : Z → Matrix ι ι ℂ)
    (hQ : ∀ k,0<k → k≤S+1 → ∀ f,SmoothColumnOn K f → SmoothColumnOn K (fun z => Q z k (f z)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) (hb : ContDiffOn ℝ ∞ b K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*S+Fintype.card ι,∀ v ≤ 3*S+Fintype.card ι,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ C : ℝ,0≤C ∧ ∀ z ∈ K,∀ p ∈ normalizedCoefficients (Q z) (R z) (L z) (B z) m (U z) (b z) S,
      RowDegree (3*S) p → ∀ x : EuclideanSpace ℝ ι,∀ j,
        ‖eval (fun i => (x i:ℂ)) (p j)‖≤C*(1+‖x‖)^(3*S+1) ∧ ∀ i,
        ‖eval (fun i => (x i:ℂ)) (envelopeRow m (H z) i (p j))‖≤C*(1+‖x‖)^(3*S+1) := by
  let menus := materialCoefficients Q R L B m U b S
  have smooth := materialCoefficients_smooth S Q R L B m hm U b hQ hR hL hB hU hb pos reserve S le_rfl
  obtain ⟨C,positive,fee⟩ := compact_polynomial_column_price K compact menus H m (3*S) smooth hH
  refine ⟨C,positive,?_⟩
  intro z hz p mem grade x j
  rw [← materialCoefficients_eval Q R L B m U b S z] at mem
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
  exact fee g hg z hz grade x j

end PrepaidMaterial

private theorem coefficientRow_congr (Q Q' : ℕ → Col ι ν → Col ι κ)
    (s : ℕ) (vs : List (Col ι ν)) (eq : ∀ k,s≤k → k<s+vs.length → Q k=Q' k) :
    coefficientRow Q s vs=coefficientRow Q' s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons f vs ih =>
    simp only [coefficientRow]
    rw [eq s le_rfl (by simp),ih (s+1) (fun k l h => eq k (by omega) (by simp only [List.length_cons]; omega))]

theorem normalizedCoefficients_congr (Q Q' : ℕ → Col ι ν → Col ι κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (b : ℂ)
    (S : ℕ) (eq : ∀ k,0<k → k≤S+1 → Q k=Q' k) :
    normalizedCoefficients Q R L B m U b S=normalizedCoefficients Q' R L B m U b S := by
  induction S with
  | zero => rfl
  | succ s ih =>
    let vs := normalizedCoefficients Q' R L B m U b s
    have len : vs.length=s+1 := normalizedCoefficients_length ..
    have both (k : ℕ) (pos : 0<k) (small : k≤2) : coefficientRow Q k vs=coefficientRow Q' k vs :=
      coefficientRow_congr Q Q' k vs (fun j lo hi => eq j (by omega) (by rw [len] at hi; omega))
    rw [normalizedCoefficients,normalizedCoefficients,ih (fun k lo hi => eq k lo (by omega))]
    change (normalizedParts Q R L B m U b vs).2::vs=(normalizedParts Q' R L B m U b vs).2::vs
    simp only [normalizedParts,both 1 (by decide) (by decide),both 2 (by decide) le_rfl,
      eq 1 (by decide) (by omega)]

/-- One compact amplitude price and the three raw observer-segment
tables pay the complete finite primary stress at this site. The same
actual polynomial list is used in the cancellation, in the normalized
price, and in the final observer sum. -/
theorem prepaid_chirped_stress_price (S : ℕ) (m : ℝ) (H : Matrix ι ι ℂ)
    (z x : EuclideanSpace ℝ ι) (car conn : EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (dir : ι → EuclideanSpace ℝ ι → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (Q : ℕ → Col ι ν → Col ι κ) (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (U : Matrix ι (Fin 2) ℂ) (d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b)
    (w : {r:ℝ // 0≤r}) (C₀ C : ℝ) (hc : 0≤C₀) (hc' : 0≤C) :
    let P := stressOperators m H z car conn dir
    let M := Complex.I • car z
    let vs := transportCoefficients P M L B m U S R
    let Y := (Real.sqrt (2*m))⁻¹ • x
    let y := fun i => (x i:ℂ)
    let F := C*(1+‖x‖)^(3*S+1)
    (∀ k,0<k → k≤S+1 → Q k=normalizedOperator ((b:ℝ):ℂ) P k) →
    (∀ p ∈ normalizedCoefficients Q R L B m U ((b:ℝ):ℂ) S,RowDegree (3*S) p →
      ∀ j,‖eval y (p j)‖ ≤ F ∧ ∀ i,‖eval y (envelopeRow m H i (p j))‖ ≤ F) →
    GradedCoefficients vs → CoefficientsVanish P vs →
    (∀ s ≤ S,SegmentMatrixPrice (fun t => Complex.I • car t) z Y d b (s+1) s C₀) →
    (∀ s ≤ S,∀ i,SegmentMatrixPrice (dir i) z Y d b s s C₀) →
    (∀ s ≤ S,SegmentMatrixPrice conn z Y d b (s-1) (max 1 s) C₀) →
    ∀ a,‖((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) (fun f => observedStress m d H z x car conn dir f a) vs‖ ≤
      ((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*
        (((Fintype.card ι:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)) := by
  intro P M vs Y y F material amplitude grade canceled ca di ga
  have length : vs.length=S+1 := transportCoefficients_length ..
  have eq := normalizedCoefficients_congr Q (normalizedOperator ((b:ℝ):ℂ) P) R L B m U ((b:ℝ):ℂ) S material
  rw [normalizedCoefficients_eq_raw P (fun k a f => stressOperators_scale m H z car conn dir k a f) R M] at eq
  have waves f (mem : f ∈ normalizeHistory ((b:ℝ):ℂ) vs) :
      ∀ j,‖eval y (f j)‖≤F ∧ ∀ i,‖eval y (envelopeRow m H i (f j))‖≤F := by
    have degree := normalized_degree vs grade ((b:ℝ):ℂ) f mem
    rw [length,Nat.add_sub_cancel] at degree
    exact amplitude f (by rw [eq]; exact mem) degree
  exact finite_observer_stress_price S m H z x car conn dir regular d b small w C₀ F hc
    (mul_nonneg hc' (pow_nonneg (by positivity) _)) vs length canceled ca di ga waves

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
