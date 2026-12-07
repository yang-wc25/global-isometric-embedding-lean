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
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
