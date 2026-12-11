import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Endpoint.AngularGaussianSourceRows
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
open scoped BigOperators Matrix ComplexConjugate Classical ComplexOrder ContDiff
set_option quotPrecheck false
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04

private abbrev Pol («ι» : Type*) := MvPolynomial «ι» ℂ
private abbrev Col («ι» ν : Type*) := ν → Pol «ι»
variable {«ι» κ ν : Type*} [Fintype «ι»] [Fintype κ] [Fintype ν]

/-- Coefficient of the actual Taylor polynomial of one matrix entry.
The direction variable is the original real Cartesian variable. -/
def entryTaylor (a : EuclideanSpace ℝ «ι» → ℂ) (z : EuclideanSpace ℝ «ι») (k : ℕ) : Pol «ι» :=
  C (k.factorial : ℂ)⁻¹ * ∑ word : Fin k → «ι»,
    C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun «ι» ℝ (word l))) *
      ∏ l, X (word l)

theorem entryTaylor_eval (a : EuclideanSpace ℝ «ι» → ℂ) (z y : EuclideanSpace ℝ «ι») (k : ℕ) :
    eval (fun i => (y i:ℂ)) (entryTaylor a z k) =
      (k.factorial:ℂ)⁻¹ * iteratedFDeriv ℝ k a z (fun _ => y) := by
  have expand := CriticalEmbedding.Endpoint.angular_multilinear_expansion (iteratedFDeriv ℝ k a z) y
  rw [entryTaylor,expand]
  simp only [map_mul,eval_C,map_sum,map_prod,eval_X,Complex.real_smul,Complex.ofReal_prod,mul_comm]

theorem entryTaylor_degree (a : EuclideanSpace ℝ «ι» → ℂ) (z : EuclideanSpace ℝ «ι») (k : ℕ) :
    (entryTaylor a z k).totalDegree ≤ k := by
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply totalDegree_finsetSum_le
  intro word _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  simpa [totalDegree_X]
    using totalDegree_finsetProd Finset.univ (fun l : Fin k => (X (word l) : Pol «ι»))

/-- Multiplication by a matrix of polynomial coefficients. -/
def polyApply (M : Matrix κ ν (Pol «ι»)) (f : Col «ι» ν) : Col «ι» κ := M *ᵥ f

/-- Real-coordinate polynomials are complexified only in their coefficients. -/
def constMatrix (M : Matrix κ ν ℂ) : Matrix κ ν (Pol «ι») := fun a i => C (M a i)

theorem polyApply_add (M : Matrix κ ν (Pol «ι»)) (f g : Col «ι» ν) :
    polyApply M (f+g) = polyApply M f+polyApply M g := Matrix.mulVec_add _ _ _

theorem polyApply_neg (M : Matrix κ ν (Pol «ι»)) (f : Col «ι» ν) :
    polyApply M (-f) = -polyApply M f := Matrix.mulVec_neg _ _

theorem polyApply_mul (M : Matrix κ ν (Pol «ι»)) (f : Col «ι» ν) (r : Pol «ι») :
    polyApply M (fun j => f j*r) = fun a => polyApply M f a*r := by
  funext a
  simp only [polyApply,Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem constMatrix_coeff (M : Matrix κ ν ℂ) (f : Col «ι» ν) (e : «ι» →₀ ℕ) (a : κ) :
    (polyApply (constMatrix M) f a).coeff e = (M *ᵥ (fun j => (f j).coeff e)) a := by
  simp only [polyApply,constMatrix,Matrix.mulVec,dotProduct,coeff_sum,coeff_C_mul]

def RowDegree {α : Type*} (d : ℕ) (f : Col «ι» α) : Prop := ∀ a,(f a).totalDegree ≤ d

theorem rowDegree_zero {α : Type*} (d : ℕ) : RowDegree («ι»:=«ι») (α:=α) d 0 := by
  intro a
  simp

theorem rowDegree_mono {α : Type*} {a b : ℕ} {f : Col «ι» α} (h : RowDegree a f) (ab : a ≤ b) :
    RowDegree b f := fun i => (h i).trans ab

theorem rowDegree_add {α : Type*} {d : ℕ} {f g : Col «ι» α} (hf : RowDegree d f) (hg : RowDegree d g) :
    RowDegree d (f+g) := fun i => (totalDegree_add _ _).trans (max_le (hf i) (hg i))

theorem rowDegree_neg {α : Type*} {d : ℕ} {f : Col «ι» α} (h : RowDegree d f) :
    RowDegree d (-f) := by
  intro i
  exact (mem_restrictTotalDegree _ d _).1 ((restrictTotalDegree «ι» ℂ d).neg_mem ((mem_restrictTotalDegree _ d _).2 (h i)))

theorem polyApply_degree (M : Matrix κ ν (Pol «ι»)) {k d : ℕ} (matrix : ∀ a i,(M a i).totalDegree ≤ k)
    {f : Col «ι» ν} (h : RowDegree d f) : RowDegree (k+d) (polyApply M f) := by
  intro a
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (matrix a i) (h i))

theorem constMatrix_degree (M : Matrix κ ν ℂ) {d : ℕ} {f : Col «ι» ν} (h : RowDegree d f) :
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
    (completeRows : M.mulVecLin.range = L.mulVecLin.ker) (f : Col «ι» κ)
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
    exact (constMatrix_coeff L f e t).symm.trans
      (congrArg (fun b : Col «ι» (Fin 2) => (b t).coeff e) left)
  exact congrFun (sectionEq y hy) a

/-- The coefficient of the chirp phase gradient in one Cartesian
component. -/
def linearPhaseRow (h : «ι» → ℂ) : Pol «ι» := ∑ i,C (h i)*X i

theorem linearPhaseRow_degree (h : «ι» → ℂ) : (linearPhaseRow h).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  simpa only [totalDegree_C,totalDegree_X,zero_add] using totalDegree_mul (C (h i) : Pol «ι») (X i)

private theorem derivative_degree (i : «ι») (p : Pol «ι») : (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro e he
  have nz := mem_support_iff.mp he
  rw [coeff_pderiv] at nz
  have raw : p.coeff (e+Finsupp.single i 1) ≠ 0 := by
    intro zero
    exact nz (by rw [zero,zero_mul])
  have h := le_totalDegree (mem_support_iff.mpr raw)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
  have shift : (∑ j : «ι»,(e + Finsupp.single i 1 : «ι» →₀ ℕ) j) = (∑ j,e j)+1 := by
    simp [Finset.sum_add_distrib,Finsupp.single_apply]
  omega

/-- The first-order polynomial action after the Gaussian change
x = √(2m)Y. The derivative multiplier is √(2m), and the phase-gradient
multiplier is its inverse. -/
def envelopeRow (m : ℝ) (H : Matrix «ι» «ι» ℂ) (a : «ι») (p : Pol «ι») : Pol «ι» :=
  C (Real.sqrt (2*m) : ℂ)*pderiv a p +
    C (Complex.I*(Real.sqrt (2*m) : ℂ)⁻¹)*linearPhaseRow (H a)*p

theorem envelopeRow_add (m : ℝ) (H : Matrix «ι» «ι» ℂ) (i : «ι») (p q : Pol «ι») :
    envelopeRow m H i (p+q) = envelopeRow m H i p+envelopeRow m H i q := by
  simp only [envelopeRow,map_add,mul_add]
  ring

theorem envelopeRow_degree (m : ℝ) (H : Matrix «ι» «ι» ℂ) (i : «ι») {d : ℕ} {p : Pol «ι»}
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
def matrixTaylor (m : ℝ) (q : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (z : EuclideanSpace ℝ «ι») (k : ℕ) : Matrix κ ν (Pol «ι») :=
  fun a i => C ((Real.sqrt (2*m):ℂ)⁻¹^k)*entryTaylor (fun y => q y a i) z k

theorem matrixTaylor_degree (m : ℝ) (q : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (z : EuclideanSpace ℝ «ι») (k : ℕ) (a : κ) (i : ν) :
    (matrixTaylor m q z k a i).totalDegree ≤ k := by
  apply (totalDegree_mul _ _).trans
  simpa only [totalDegree_C,zero_add] using entryTaylor_degree (fun y => q y a i) z k

/-- Coefficients of the order j ≥ 2 statement in the paper. The
connection matrix is the signed zeroth-order term of the covariant
derivative. It starts precisely two orders later than the real carrier. -/
def higherStress (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (k : ℕ) (f : Col «ι» ν) : Col «ι» κ :=
  polyApply (matrixTaylor m (fun y => Complex.I • carrier y) z (k+2)) f +
  (∑ i, polyApply (matrixTaylor m (direction i) z (k+1)) (fun j => envelopeRow m H i (f j))) +
    polyApply (matrixTaylor m connection z k) f

theorem higherStress_degree (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) (k : ℕ) (f : Col «ι» ν)
    {d : ℕ} (hf : RowDegree d f) :
    RowDegree (k+2+d) (higherStress m H z carrier connection direction k f) := by
  unfold higherStress
  refine rowDegree_add (rowDegree_add
    (polyApply_degree _ (matrixTaylor_degree m (fun y => Complex.I • carrier y) z (k+2)) hf) ?_) ?_
  · intro a
    simp only [Finset.sum_apply]
    apply totalDegree_finsetSum_le
    intro i _
    exact (polyApply_degree _ (matrixTaylor_degree m (direction i) z (k+1))
      (f:=fun j => envelopeRow m H i (f j)) (fun j => envelopeRow_degree m H i (hf j)) a).trans
      (by omega)
  · exact rowDegree_mono (polyApply_degree _ (matrixTaylor_degree m connection z k) hf) (by omega)

/-- A scalar polynomial multiplying a fixed cotangent or output column. -/
def rankOne {a : Type*} (v : a → ℂ) (r : Pol «ι») : Col «ι» a := fun j => C (v j)*r

theorem apply_rankOne (M : Matrix κ ν ℂ) (v : ν → ℂ) (r : Pol «ι») :
    polyApply (constMatrix M) (rankOne v r) = rankOne (M *ᵥ v) r := by
  funext a
  simp only [polyApply,constMatrix,rankOne,Matrix.mulVec,dotProduct,map_sum,map_mul,Finset.sum_mul,mul_assoc]

theorem rankOne_degree {a : Type*} (v : a → ℂ) (r : Pol «ι») : RowDegree r.totalDegree (rankOne v r) := by
  intro j
  simpa only [rankOne,totalDegree_C,zero_add] using totalDegree_mul (C (v j) : Pol «ι») r

private theorem rankOne_zero {a : Type*} (r : Pol «ι») : rankOne (0:a → ℂ) r = 0 := by
  funext i
  simp [rankOne]

/-- Dᵢ is the centered coefficient of xᵢ in the sum of the spatial
derivative of the carrier symbol and the quadratic phase contribution. -/
def drift (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ) (i : «ι») :
    Matrix κ ν ℂ := spatial i + ∑ t, H t i • direction t

theorem drift_column (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    (B : ν → ℂ) (i : «ι») :
    drift spatial direction H i *ᵥ B = (firstCoefficient spatial direction B H).col i := by
  funext a
  simp only [drift,Matrix.add_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,firstCoefficient,symbolColumns,Matrix.col,Matrix.transpose_apply,
    Matrix.add_apply,Matrix.mul_apply,mul_comm]

/-- The full first Taylor operator before cokernel projection. The two
terms use the very same directional and spatial matrices as Dᵢ. -/
def firstStress (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    (f : Col «ι» ν) : Col «ι» κ :=
  let t : ℂ := Real.sqrt (2*m)
  (∑ i, (C (Complex.I*t⁻¹)*X i) • polyApply (constMatrix (drift spatial direction H i)) f) +
    ∑ i, (C t : Pol «ι») • polyApply (constMatrix (direction i)) (fun j => pderiv i (f j))

theorem firstStress_add (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    (f g : Col «ι» ν) :
    firstStress m spatial direction H (f+g) = firstStress m spatial direction H f+firstStress m spatial direction H g := by
  have derivative (i : «ι») : (fun j => pderiv i ((f+g) j)) =
      (fun j => pderiv i (f j))+(fun j => pderiv i (g j)) := by
    funext j
    exact map_add _ _ _
  simp only [firstStress,derivative,polyApply_add,smul_add,Finset.sum_add_distrib]
  abel

theorem firstStress_degree (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    {f : Col «ι» ν} {d : ℕ} (hf : RowDegree d f) :
    RowDegree (1+d) (firstStress m spatial direction H f) := by
  unfold firstStress
  apply rowDegree_add
  · intro a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    apply Nat.add_le_add _ (constMatrix_degree _ hf a)
    simpa only [totalDegree_C,totalDegree_X,zero_add] using
      totalDegree_mul (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹) : Pol «ι») (X i)
  · intro a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (constMatrix_degree (direction i) (f:=fun j => pderiv i (f j))
      (fun j => (derivative_degree i (f j)).trans (hf j)) a).trans (by omega)

/-- Project the first operator on a rank-one polynomial covector.
The order-zero-in-derivatives and order-one-in-derivatives coefficients
are displayed separately. -/
theorem firstStress_rankOne (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (r : Pol «ι») (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      (∑ i,C ((L * firstCoefficient spatial direction B H) a i) *
        (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹)*X i*r)) +
      ∑ i,C ((L * symbolColumns direction B) a i) *
        (C (Real.sqrt (2*m):ℂ)*pderiv i r) := by
  have dp (i : «ι») : (fun j => pderiv i (rankOne B r j)) = rankOne B (pderiv i r) := by
    funext j
    simp only [rankOne,pderiv_C_mul]
  have composition (T : Matrix κ ν ℂ) (q : Pol «ι») (s : Pol «ι») :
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
theorem firstStress_null (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ) (H : Matrix «ι» «ι» ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (sym : H.transpose = H)
    (interp : H*(L*symbolColumns direction B).transpose = -(L*symbolColumns spatial B).transpose)
    (r : Pol «ι») (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      gaussianPolynomialDerivative m ((L*symbolColumns direction B) a) r := by
  rw [firstStress_rankOne,firstCoefficient_left spatial direction B L H sym interp]
  simp only [Matrix.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  change _ = (Real.sqrt (2*m):ℂ) • (∑ i, C ((L*symbolColumns direction B) a i)*pderiv i r)
  rw [MvPolynomial.smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 900000 in
/-- In a whitened real chart the conjugate polarization has the opposite
Gaussian creation operator. The order-zero coefficient is the difference
H−conj H = 2mi I. -/
theorem firstStress_conjugate (m : ℝ) (hm : 0<m) (spatial direction : «ι» → Matrix κ ν ℂ)
    (H : Matrix «ι» «ι» ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (U : Matrix «ι» (Fin 2) ℂ)
    (slope : ∀ a i,(L*symbolColumns direction B) a i = conj (U i a))
    (chirp : ∀ a i,(L*firstCoefficient spatial direction B H) a i =
      (2*(m:ℂ)*Complex.I)*conj (U i a))
    (r : Pol «ι») (a : Fin 2) :
    polyApply (constMatrix L) (firstStress m spatial direction H (rankOne B r)) a =
      -gaussianPolynomialAdjoint m (U.col a) r := by
  let t : ℂ := Real.sqrt (2*m)
  have tne : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have sq : t*t=2*(m:ℂ) := by
    dsimp only [t]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (show 0 ≤ 2*m by positivity)]
    push_cast <;> rfl
  have scalar (z : ℂ) : (2*(m:ℂ)*Complex.I*z)*(Complex.I*t⁻¹) = -(t*z) := by
    calc
      _ = (t*t)*(Complex.I*Complex.I)*z*t⁻¹ := by rw [sq]; ring
      _ = _ := by rw [Complex.I_mul_I]; field_simp [tne] <;> ring
  rw [firstStress_rankOne]
  simp only [slope,chirp]
  change _ = -(t • ∑ i,C (conj (U i a))*polynomialCreation i r)
  rw [MvPolynomial.smul_eq_C_mul]
  rw [Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hscalar := congrArg (fun z : ℂ => (C z : Pol «ι»)) (scalar (conj (U i a)))
  simp only [map_mul,map_neg,t] at hscalar ⊢
  unfold polynomialCreation
  linear_combination (X i*r)*hscalar

def conjugateMatrix {a b : Type*} (A : Matrix a b ℂ) : Matrix a b ℂ := fun i j => conj (A i j)

private theorem conjugate_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    conjugateMatrix (A*B) = conjugateMatrix A*conjugateMatrix B := by
  ext i j
  simp [conjugateMatrix,Matrix.mul_apply]

private theorem conjugate_add {a b : Type*} (A B : Matrix a b ℂ) :
    conjugateMatrix (A+B) = conjugateMatrix A+conjugateMatrix B := by
  ext i j
  simp [conjugateMatrix]

private theorem conjugate_symbolColumns (T : «ι» → Matrix κ ν ℂ) (realT : ∀ i,conjugateMatrix (T i)=T i)
    (B : ν → ℂ) : conjugateMatrix (symbolColumns T B) = symbolColumns T (fun i => conj (B i)) := by
  ext a i
  have he (j : ν) : conj (T i a j) = T i a j := congrFun (congrFun (realT i) a) j
  simp [conjugateMatrix,symbolColumns,Matrix.mulVec,dotProduct,he]

/-- The conjugate drift is a consequence of the interpolation for B
and of the positive normalized imaginary Hessian. It is not a second
transport condition on the conjugate covector. -/
theorem conjugate_drift_of_interpolation (m : ℝ) (spatial direction : «ι» → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (H : Matrix «ι» «ι» ℂ) (B : ν → ℂ)
    (realL : ∀ a i,conj (L a i)=L a i)
    (realT : ∀ i a j,conj (spatial i a j)=spatial i a j)
    (realS : ∀ i a j,conj (direction i a j)=direction i a j)
    (sym : H.transpose=H) (imag : H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix «ι» «ι» ℂ))
    (interp : H*(L*symbolColumns direction B).transpose = -(L*symbolColumns spatial B).transpose) :
    let B' := fun i => conj (B i)
    let U := (L*symbolColumns direction B).transpose
    (∀ a i,(L*symbolColumns direction B') a i = conj (U i a)) ∧
    ∀ a i,(L*firstCoefficient spatial direction B' H) a i=(2*(m:ℂ)*Complex.I)*conj (U i a) := by
  intro B' U
  have rL : conjugateMatrix L=L := funext fun a => funext (realL a)
  have rT (i : «ι») : conjugateMatrix (spatial i)=spatial i := funext fun a => funext (realT i a)
  have rS (i : «ι») : conjugateMatrix (direction i)=direction i := funext fun a => funext (realS i a)
  have conjugated := congrArg conjugateMatrix (firstCoefficient_left spatial direction B L H sym interp)
  have z : conjugateMatrix (0:Matrix (Fin 2) «ι» ℂ)=0 := by ext; simp [conjugateMatrix]
  simp only [firstCoefficient,conjugate_mul,conjugate_add,rL,conjugate_symbolColumns spatial rT,
    conjugate_symbolColumns direction rS,z] at conjugated
  have trans : L*symbolColumns direction B'=conjugateMatrix (L*symbolColumns direction B) := by
    rw [conjugate_mul,rL,conjugate_symbolColumns direction rS]
  have column (a : Fin 2) (i : «ι») : (L*symbolColumns direction B') a i = conj (U i a) := by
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
def stressOperators (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) :
    ℕ → Col «ι» ν → Col «ι» κ
  | 0 => polyApply (constMatrix (Complex.I • carrier z))
  | 1 => firstStress m
      (fun i a j => fderiv ℝ (fun y => carrier y a j) z (EuclideanSpace.basisFun «ι» ℝ i))
      (fun i => direction i z) H
  | k+2 => higherStress m H z carrier connection direction k

theorem stressOperators_degree (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) (k : ℕ)
    {d : ℕ} {f : Col «ι» ν} (hf : RowDegree d f) :
    RowDegree (k+d) (stressOperators m H z carrier connection direction k f) := by
  match k with
  | 0 => simpa only [stressOperators,Nat.zero_add] using constMatrix_degree (Complex.I • carrier z) hf
  | 1 => exact firstStress_degree _ _ _ _ hf
  | k+2 => exact higherStress_degree _ _ _ _ _ _ _ _ hf

/-- A finite Cauchy diagonal. The head of the list is the most recent
coefficient, so the operator order increases along the stored list. -/
def coefficientRow (P : ℕ → Col «ι» ν → Col «ι» κ) : ℕ → List (Col «ι» ν) → Col «ι» κ
  | _, [] => 0
  | s,v::vs => P s v+coefficientRow P (s+1) vs

/-- Every prefix equation of the polynomial, including its constant
coefficient, vanishes as a full output column. -/
def CoefficientsVanish (P : ℕ → Col «ι» ν → Col «ι» κ) : List (Col «ι» ν) → Prop
  | [] => True
  | v::vs => P 0 v+coefficientRow P 1 vs=0 ∧ CoefficientsVanish P vs

/-- The degree of Cⱼ is bounded by 3j, with the original constant B
at the bottom of the list. -/
def GradedCoefficients : List (Col «ι» ν) → Prop
  | [] => True
  | v::vs => RowDegree (3*vs.length) v ∧ GradedCoefficients vs

theorem coefficientRow_degree (P : ℕ → Col «ι» ν → Col «ι» κ)
    (action : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (vs : List (Col «ι» ν)) (grade : GradedCoefficients vs) (s : ℕ) :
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
theorem finite_forcing_degrees (P : ℕ → Col «ι» ν → Col «ι» κ)
    (action : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (L : Matrix (Fin 2) κ ℂ) (vs : List (Col «ι» ν)) (nonempty : 0<vs.length)
    (grade : GradedCoefficients vs) (v : Col «ι» ν) (hv : RowDegree (3*vs.length-2) v) :
    RowDegree (3*vs.length-2) (coefficientRow P 1 vs) ∧
    RowDegree (3*vs.length-1) (polyApply (constMatrix L) (P 1 v+coefficientRow P 2 vs)) := by
  refine ⟨rowDegree_mono (coefficientRow_degree P action vs grade 1) (by omega),?_⟩
  apply constMatrix_degree
  apply rowDegree_add (rowDegree_mono (action 1 _ _ hv) (by omega))
  exact rowDegree_mono (coefficientRow_degree P action vs grade 2) (by omega)

/-- Compute one more coefficient with the actual compatible Gaussian
primitive. No unknown coefficient and no next obstruction is provided. -/
def transportStep (P : ℕ → Col «ι» ν → Col «ι» κ) (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (vs : List (Col «ι» ν))
    (R : Matrix ν κ ℂ := complementaryMatrix M) : Col «ι» ν :=
  let image := -polyApply (constMatrix R) (coefficientRow P 1 vs)
  let g := -polyApply (constMatrix L) (P 1 image + coefficientRow P 2 vs)
  let solved := transportPair (3*vs.length-2) m U (g 0) (g 1)
  image+(rankOne B solved.1+rankOne (fun i => conj (B i)) solved.2)

/-- Fix the real covector and recursively choose all higher cotangent
coefficients, independently of any physical patch cutoff. -/
def transportCoefficients (P : ℕ → Col «ι» ν → Col «ι» κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ)
    (j : ℕ) (R : Matrix ν κ ℂ := complementaryMatrix M) : List (Col «ι» ν) :=
  match j with
  | 0 => [rankOne B 1]
  | k+1 =>
    let vs := transportCoefficients P M L B m U k R
    transportStep P M L B m U vs R :: vs

@[simp] theorem transportCoefficients_length (P : ℕ → Col «ι» ν → Col «ι» κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (j : ℕ)
    (R : Matrix ν κ ℂ := complementaryMatrix M) :
    (transportCoefficients P M L B m U j R).length=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [transportCoefficients,List.length_cons,ih]

private theorem advance_transport (P : ℕ → Col «ι» ν → Col «ι» κ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (hm : 0<m) (U : Matrix «ι» (Fin 2) ℂ)
    (degree : ∀ k d f,RowDegree d f → RowDegree (k+d) (P k f))
    (zeroth : P 0=polyApply (constMatrix M)) (first_add : ∀ f g,P 1 (f+g)=P 1 f+P 1 g)
    (completeRows : M.mulVecLin.range=L.mulVecLin.ker)
    (null : M*ᵥB=0) (barNull : M*ᵥ(fun i => conj (B i))=0)
    (hG : (twoColumnGram U).PosDef)
    (read : ∀ f g a,
      polyApply (constMatrix L) (P 1 (rankOne B f+rankOne (fun i => conj (B i)) g)) a =
        gaussianPolynomialDerivative m (U.col a) f-gaussianPolynomialAdjoint m (U.col a) g)
    (vs : List (Col «ι» ν)) (nonempty : 0<vs.length)
    (reserve : ∀ u ≤ 3*vs.length-2+Fintype.card «ι»,∀ v ≤ 3*vs.length-2+Fintype.card «ι»,
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0)
    (R : Matrix ν κ ℂ) (sectionEq : ∀ y ∈ M.mulVecLin.range,M *ᵥ (R *ᵥ y)=y)
    (grade : GradedCoefficients vs) (old : CoefficientsVanish P vs)
    (paid : polyApply (constMatrix L) (coefficientRow P 1 vs)=0) :
    let extended := transportStep P M L B m U vs R :: vs
    GradedCoefficients extended ∧ CoefficientsVanish P extended ∧
      polyApply (constMatrix L) (coefficientRow P 1 extended)=0 := by
  intro extended
  let «D» := 3*vs.length-2
  let prev := coefficientRow P 1 vs
  let image := -polyApply (constMatrix R) prev
  let g := -polyApply (constMatrix L) (P 1 image+coefficientRow P 2 vs)
  let pair := transportPair «D» m U (g 0) (g 1)
  let correction := rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2
  have prevDegree : RowDegree «D» prev := rowDegree_mono (coefficientRow_degree P degree vs grade 1) (by dsimp [«D»]; omega)
  have imageDegree : RowDegree «D» image := rowDegree_neg (constMatrix_degree _ prevDegree)
  have forceDegree : RowDegree (3*vs.length-1) g :=
    rowDegree_neg (finite_forcing_degrees P degree L vs nonempty grade image imageDegree).2
  have enough : 3*vs.length-1 ≤ «D»+1 := by dsimp [«D»]; omega
  obtain ⟨boundY,boundA,firstRow,secondRow⟩ := transportPair_spec «D» m hm U hG reserve (g 0) (g 1)
    ((forceDegree 0).trans enough) ((forceDegree 1).trans enough)
  have solve (a : Fin 2) : gaussianPolynomialDerivative m (U.col a) pair.1 -
      gaussianPolynomialAdjoint m (U.col a) pair.2=g a := by
    fin_cases a
    · exact firstRow
    · exact secondRow
  have correctionDegree : RowDegree (3*vs.length) correction := rowDegree_add
    (rowDegree_mono (rankOne_degree B pair.1) (boundA.trans (by dsimp [«D»]; omega)))
    (rowDegree_mono (rankOne_degree _ pair.2) (boundY.trans (by dsimp [«D»]; omega)))
  have zeroCorrection : polyApply (constMatrix M) correction=0 := by
    simp only [correction,polyApply_add,apply_rankOne,null,barNull,rankOne_zero,add_zero]
  have imageEq : polyApply (constMatrix M) image= -prev := by
    rw [show image= -polyApply (constMatrix R) prev from rfl,polyApply_neg,
      complementary_polynomial M L completeRows prev paid R sectionEq]
  refine ⟨⟨rowDegree_add (rowDegree_mono imageDegree (by dsimp [«D»]; omega)) correctionDegree,grade⟩,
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

set_option maxHeartbeats 1000000 in
/-- Full finite recursion for the actual Taylor operators. The
imaginary Hessian is expressed in a real whitened chart. All spectral
denominators are bought up to one finite degree before running the
recursion. None of its equations is an input. -/
theorem actual_stress_transport_coefficients [DecidableEq «ι»] (S : ℕ) (m : ℝ) (hm : 0<m)
    (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) :
    let T := fun i a j => fderiv ℝ (fun y => carrier y a j) z (EuclideanSpace.basisFun «ι» ℝ i)
    let A := fun i => direction i z
    let M := Complex.I • carrier z
    let U := (L*symbolColumns A B).transpose
    let P := stressOperators m H z carrier connection direction
    (∀ a i,conj (L a i)=L a i) → (∀ i a j,conj (T i a j)=T i a j) →
    (∀ i a j,conj (A i a j)=A i a j) → (∀ a j,conj (carrier z a j)=carrier z a j) →
    H.transpose=H → H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix «ι» «ι» ℂ) →
    H*U= -(L*symbolColumns T B).transpose → carrier z *ᵥ B=0 →
    M.mulVecLin.range=L.mulVecLin.ker → (twoColumnGram U).PosDef →
    (∀ u ≤ 3*S+Fintype.card «ι»,∀ v ≤ 3*S+Fintype.card «ι»,
      ((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
        ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U) ≠ 0) →
    ∀ R : Matrix ν κ ℂ, (∀ y ∈ M.mulVecLin.range, M *ᵥ (R *ᵥ y)=y) → ∀ j ≤ S,
      let coeffs := transportCoefficients P M L B m U j R
      coeffs.length=j+1 ∧ GradedCoefficients coeffs ∧ CoefficientsVanish P coeffs ∧
        polyApply (constMatrix L) (coefficientRow P 1 coeffs)=0 := by
  intro T A M U P rL rT rA rM sym imag interp null completeRows pos reserve
  let dec₀ := (inferInstance : DecidableEq «ι»)
  have imagAll : ∀ inst : DecidableEq «ι», letI := inst; H-conjugateMatrix H=(2*(m:ℂ)*Complex.I) • (1:Matrix «ι» «ι» ℂ) := by
    intro inst
    have ei : inst = dec₀ := Subsingleton.elim _ _
    subst inst
    exact imag
  have conjug := conjugate_drift_of_interpolation m T A L H B rL rT rA sym
    (imagAll (fun a b => Classical.propDecidable (a = b))) interp
  have barNull : carrier z *ᵥ (fun i => conj (B i))=0 := by
    funext a
    have e := congrArg conj (congrFun null a)
    simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,rM,Pi.zero_apply,map_zero] using e
  have zeroB : M*ᵥB=0 := by simp [M,Matrix.smul_mulVec,null]
  have zeroBar : M*ᵥ(fun i => conj (B i))=0 := by simp [M,Matrix.smul_mulVec,barNull]
  have linearFirst (f g : Col «ι» ν) : P 1 (f+g)=P 1 f+P 1 g := firstStress_add m T A H f g
  have read (f g : Pol «ι») (a : Fin 2) :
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
      change (Real.sqrt (2*m):ℂ) • (∑ i,C ((L*symbolColumns A B) a i)*pderiv i (1:Pol «ι»))=0
      simp
  | succ j ih =>
    intro small
    obtain ⟨len,grade,old,paid⟩ := ih (by omega)
    refine ⟨transportCoefficients_length P M L B m U (j+1) R,?_⟩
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

private theorem evaluation_tail (P : ℕ → Col «ι» ν → Col «ι» κ) (x : «ι» → ℂ) (a : κ)
    (k : ℕ) (vs : List (Col «ι» ν)) :
    tailValue (fun k f => eval x (P k f a)) k vs=eval x (coefficientRow P k vs a) := by
  induction vs generalizing k with
  | nil => simp [coefficientRow,tailValue]
  | cons v vs ih => simp only [coefficientRow,tailValue,Pi.add_apply,map_add,ih]

/-- Exact observer identity for any width-dependent realization of
the differential operator. After cancellation no component of the
physical Taylor remainder is discarded. -/
theorem waveValue_eq_surviving_tails (P : ℕ → Col «ι» ν → Col «ι» κ)
    (x : «ι» → ℂ) (a : κ) (d : ℂ) (Q : ℕ → Col «ι» ν → ℂ)
    (advance : ∀ k f,Q k f=eval x (P k f a)+d*Q (k+1) f)
    (vs : List (Col «ι» ν)) (vanish : CoefficientsVanish P vs) :
    waveValue d (Q 0) vs=d^vs.length*tailValue Q 1 vs := by
  induction vs with
  | nil => simp [waveValue,tailValue]
  | cons v vs ih =>
    obtain ⟨zero,old⟩ := vanish
    have z : eval x (P 0 v a)+eval x (coefficientRow P 1 vs a)=0 := by
      simpa only [Pi.add_apply,Pi.zero_apply,map_add,map_zero] using congrArg (fun f : Col «ι» κ => eval x (f a)) zero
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
def observedStress (m d : ℝ) (H : Matrix «ι» «ι» ℂ) (z x : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (f : Col «ι» ν) (a : κ) : ℂ :=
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
    (H : Matrix «ι» «ι» ℂ) (z x : EuclideanSpace ℝ «ι»)
    (carrier connection : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (direction : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (vs : List (Col «ι» ν)) (len : vs.length=S+1)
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
  let r : X₀ → ℝ := fun y => mixedStressCovector j ξ
    (InnerProductSpace.toDual ℝ X₀ (EuclideanSpace.basisFun (Fin n) ℝ i)) (rows y a)
  have hr : DifferentiableAt ℝ r z := reg
  have eqf : (fun y => physicalKernelSymbol j rows ξ y a i) = Complex.ofRealCLM ∘ r := rfl
  rw [eqf, (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv]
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
  ring_nf <;> rfl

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
theorem matrixTaylor_eval (m : ℝ) (q : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (z x : EuclideanSpace ℝ «ι») (k : ℕ) (a : κ) (j : ν) :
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
  ring_nf <;> rfl

/-- Physical matrix entries inherit the native buffer price at every
nonconstant order. Both the derivative segment and all subtracted terms
use the same observer and the same matrix. -/
theorem divided_matrix_entry_price (m : ℝ) (q : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (z x : EuclideanSpace ℝ «ι») (a : κ) (j : ν) (d b : {r:ℝ // 0<r}) (k beta : ℕ) (C₀ : ℝ) :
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
    ((Matrix.isUnit_iff_isUnit_det H).mpr unit)
  have inj : Function.Injective A.mulVecLin := by
    intro u v huv
    apply hinj
    have e : probe *ᵥ ((M*cols) *ᵥ u) = probe *ᵥ ((M*cols) *ᵥ v) := congrArg (probe *ᵥ ·) huv
    simpa only [H, Matrix.mul_assoc, ← Matrix.mulVec_mulVec] using e
  have subset : A.mulVecLin.range ≤ M.mulVecLin.range := by
    rintro y ⟨v,rfl⟩
    exact ⟨cols*ᵥv,Matrix.mulVec_mulVec ..⟩
  have eqRange := Submodule.eq_of_le_of_finrank_le subset
    (rank.trans_eq (by rw [LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card]))
  intro y hy
  rw [← eqRange] at hy
  obtain ⟨v,rfl⟩ := hy
  have h : H⁻¹ *ᵥ (probe *ᵥ (A *ᵥ v))=v := by
    have hp : probe * A = H := (Matrix.mul_assoc probe M cols).symm
    calc
      H⁻¹ *ᵥ (probe *ᵥ (A *ᵥ v)) = H⁻¹ *ᵥ ((probe*A) *ᵥ v) :=
        congrArg (H⁻¹ *ᵥ ·) (Matrix.mulVec_mulVec ..)
      _ = (H⁻¹ * H) *ᵥ v := by rw [hp, Matrix.mulVec_mulVec]
      _ = v := by rw [Matrix.nonsing_inv_mul H unit, Matrix.one_mulVec]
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

set_option maxHeartbeats 900000 in
/-- The right inverse used by the coefficient recursion is differentiable
on the whole nonvanishing pivot, including where different singular values
of the rectangular symbol happen to coincide. -/
theorem pivotComplement_smooth (probe : Matrix τ κ ℂ) (cols : Matrix ν τ ℂ)
    {M : Z → Matrix κ ν ℂ} (smooth : ∀ a i,ContDiffOn ℝ ∞ (fun z => M z a i) Ω)
    (unit : ∀ z ∈ Ω,(probe*M z*cols).det ≠ 0) (i : ν) (a : κ) :
    ContDiffOn ℝ ∞ (fun z => pivotComplement probe cols (M z) i a) Ω := by
  let A := fun z => probe*M z*cols
  have mat (r s : τ) : ContDiffOn ℝ ∞ (fun z => A z r s) Ω :=
    matrix_entry_product (A := fun z => probe * M z) (B := fun _ : Z => cols)
      (matrix_entry_product (A := fun _ : Z => probe) (B := M) (fun _ _ => contDiffOn_const) smooth)
      (fun _ _ => contDiffOn_const) r s
  have inv (r s : τ) : ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ r s) Ω := by
    have adj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate r s) Ω := by
      simp only [Matrix.adjugate_apply]
      apply pivot_det_smooth (A := fun z => (A z).updateRow s (Pi.single r 1))
      intro t u
      by_cases h : t=s
      · subst t; simp only [Matrix.updateRow_self]; fun_prop
      · simp only [Matrix.updateRow_ne h]; exact mat t u
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
    exact ((pivot_det_smooth mat).inv unit).mul adj
  change ContDiffOn ℝ ∞ (fun z => (cols * (A z)⁻¹ * probe) i a) Ω
  exact matrix_entry_product (A := fun z => cols * (A z)⁻¹) (B := fun _ : Z => probe)
    (matrix_entry_product (A := fun _ : Z => cols) (B := fun z => (A z)⁻¹)
      (fun _ _ => contDiffOn_const) inv) (fun _ _ => contDiffOn_const) i a

end FixedMinor

/-- The finite Cartesian primitive and the finite curl inverse are linear
in both incoming rows. Their material dependence is kept fixed here. -/
theorem slicePrimitive_scale (T : Module.End ℂ (Pol «ι»)) (u : Pol «ι») (a : ℂ)
    (n k : ℕ) (f : Pol «ι») : slicePrimitive T u n k (a • f)=a • slicePrimitive T u n k f := by
  induction n generalizing k f with
  | zero => simp [slicePrimitive]
  | succ n ih =>
    simp only [slicePrimitive,map_smul,ih,mul_smul_comm,← smul_sub,smul_comm a]

theorem cartesianPrimitive_scale («D» : ℕ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ)
    (L : Matrix (Fin 2) «ι» ℂ) (a : ℂ) (f g : Pol «ι») :
    cartesianPrimitive «D» m U L (a • f) (a • g)=a • cartesianPrimitive «D» m U L f g := by
  simp only [cartesianPrimitive,slicePrimitive_scale,map_smul,← smul_sub,← smul_add]

theorem transportPair_scale («D» : ℕ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (a : ℂ) (f g : Pol «ι») :
    transportPair «D» m U (a • f) (a • g) =
      (a • (transportPair «D» m U f g).1,a • (transportPair «D» m U f g).2) := by
  simp only [transportPair,map_smul,← smul_sub,← smul_add,cartesianPrimitive_scale]

theorem rankOne_scale {α : Type*} (v : α → ℂ) (a : ℂ) (f : Pol «ι») :
    rankOne v (a • f)=a • rankOne v f := by
  funext j
  simp only [rankOne,Pi.smul_apply,mul_smul_comm]

theorem polyApply_scale (M : Matrix κ ν (Pol «ι»)) (a : ℂ) (f : Col «ι» ν) :
    polyApply M (a • f)=a • polyApply M f := Matrix.mulVec_smul _ _ _

/-- The normalized labels are exactly bʲ times the corresponding physical
coefficients, including the unchanged constant label. -/
def normalizeHistory (b : ℂ) : List (Col «ι» ν) → List (Col «ι» ν)
  | [] => []
  | v::vs => (b^vs.length • v)::normalizeHistory b vs

@[simp] theorem normalizeHistory_length (b : ℂ) (vs : List (Col «ι» ν)) :
    (normalizeHistory b vs).length=vs.length := by induction vs <;> simp [normalizeHistory, *]

/-- The positive-order operators acting on normalized data carry bᵏ⁻¹.
In particular P₁ has no buffer denominator. -/
def normalizedOperator (b : ℂ) (P : ℕ → Col «ι» ν → Col «ι» κ) (k : ℕ) (v : Col «ι» ν) :
    Col «ι» κ := b^(k-1) • P k v

/-- The common power of a complete Cauchy diagonal, before either
inverse is applied. Only nonnegative powers occur, even for empty lists. -/
theorem normalized_coefficientRow (P : ℕ → Col «ι» ν → Col «ι» κ)
    (scale : ∀ (k : ℕ) (a : ℂ) (f : Col «ι» ν), P k (a • f) = a • P k f) (b : ℂ)
    (s : ℕ) (hs : 0<s) (vs : List (Col «ι» ν)) :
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
def normalizedParts (Q : ℕ → Col «ι» ν → Col «ι» κ) (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) (vs : List (Col «ι» ν)) :
    Col «ι» ν × Col «ι» ν :=
  let image := -polyApply (constMatrix R) (coefficientRow Q 1 vs)
  let g := -polyApply (constMatrix L) (b • Q 1 image + coefficientRow Q 2 vs)
  let pair := transportPair (3*vs.length-2) m U (g 0) (g 1)
  (image,b • image+(rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2))

theorem normalizedParts_eq_raw (P : ℕ → Col «ι» ν → Col «ι» κ)
    (scale : ∀ (k : ℕ) (a : ℂ) (f : Col «ι» ν), P k (a • f) = a • P k f) (R : Matrix ν κ ℂ)
    (M : Matrix κ ν ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) (vs : List (Col «ι» ν)) (nonempty : 0<vs.length) :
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
    simp only [normalizedOperator,Nat.sub_self,pow_zero,one_smul,scale,smul_smul,one_mul,one,diag₂,
      ← smul_add,polyApply_scale,smul_neg,g]
  refine ⟨imageEq,?_⟩
  dsimp only [paid,normalizedParts]
  rw [imageEq,measured,normalizeHistory_length]
  simp only [Pi.smul_apply,transportPair_scale,rankOne_scale,smul_smul,one]
  change _=b^vs.length • (image+(rankOne B pair.1+rankOne (fun i => conj (B i)) pair.2))
  simp only [smul_add,pair]

/-- Normalized recurrence is defined at b=0 by the same formula; only
the equality with an unnormalized physical family uses b>0 downstream. -/
def normalizedCoefficients (Q : ℕ → Col «ι» ν → Col «ι» κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) :
    ℕ → List (Col «ι» ν)
  | 0 => [rankOne B 1]
  | k+1 =>
    let vs := normalizedCoefficients Q R L B m U b k
    (normalizedParts Q R L B m U b vs).2 :: vs

@[simp] theorem normalizedCoefficients_length (Q : ℕ → Col «ι» ν → Col «ι» κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) (j : ℕ) :
    (normalizedCoefficients Q R L B m U b j).length=j+1 := by induction j <;> simp [normalizedCoefficients, *]

theorem normalizedCoefficients_eq_raw (P : ℕ → Col «ι» ν → Col «ι» κ)
    (scale : ∀ (k : ℕ) (a : ℂ) (f : Col «ι» ν), P k (a • f) = a • P k f) (R : Matrix ν κ ℂ) (M : Matrix κ ν ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) (j : ℕ) :
    normalizedCoefficients (normalizedOperator b P) R L B m U b j =
      normalizeHistory b (transportCoefficients P M L B m U j R) := by
  induction j with
  | zero => simp [normalizedCoefficients,transportCoefficients,normalizeHistory]
  | succ j ih =>
    let vs := transportCoefficients P M L B m U j R
    have pos : 0<vs.length := by simp [vs]
    simp only [normalizedCoefficients,transportCoefficients,normalizeHistory,ih]
    exact congrArg (fun head : Col «ι» ν => head :: normalizeHistory b vs)
      (normalizedParts_eq_raw P scale R M L B m U b vs pos).2


section MaterialOperations

private theorem envelopeRow_scale (m : ℝ) (H : Matrix «ι» «ι» ℂ) (i : «ι») (a : ℂ) (f : Pol «ι») :
    envelopeRow m H i (a • f)=a • envelopeRow m H i f := by
  simp only [envelopeRow,smul_eq_C_mul,pderiv_C_mul]
  ring

/-- Scalar linearity for exactly the original three matrix groups,
including the unweighted lower-order covariant derivative. -/
theorem stressOperators_scale (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (car conn : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (dir : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) (k : ℕ) (a : ℂ) (f : Col «ι» ν) :
    stressOperators m H z car conn dir k (a • f)=a • stressOperators m H z car conn dir k f := by
  have dAns (i : «ι») : (fun j => pderiv i ((a • f) j))=a • (fun j => pderiv i (f j)) := by
    funext j
    simp only [Pi.smul_apply,smul_eq_C_mul,pderiv_C_mul]
  have eAns (i : «ι») :
      (fun j => envelopeRow m H i ((a • f) j))=a • (fun j => envelopeRow m H i (f j)) :=
    funext fun j => envelopeRow_scale .. 
  match k with
  | 0 => exact polyApply_scale .. 
  | 1 =>
    simp only [stressOperators,firstStress,polyApply_scale,dAns,Finset.smul_sum,smul_add,smul_comm a]
  | k+2 =>
    simp only [stressOperators,higherStress,polyApply_scale,eAns,Finset.smul_sum,smul_add]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}

def SmoothColumnOn (Ω : Set Z) (f : Z → Col «ι» ν) : Prop :=
  ∀ i,SmoothCoefficientsOn Ω (fun z => f z i)

private theorem smoothCol_zero : SmoothColumnOn («ι»:=«ι») (ν:=ν) Ω (fun _ => 0) :=
  fun _ => SmoothCoefficientsOn.const 0

private theorem smoothCol_add {f g : Z → Col «ι» ν} (hf : SmoothColumnOn Ω f) (hg : SmoothColumnOn Ω g) :
    SmoothColumnOn Ω (fun z => f z+g z) := fun i => (hf i).add (hg i)

private theorem smoothCol_neg {f : Z → Col «ι» ν} (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => -f z) := by
  intro i e
  simp only [Pi.neg_apply,coeff_neg]
  exact (hf i e).neg

private theorem smoothCol_scale {f : Z → Col «ι» ν} (hf : SmoothColumnOn Ω f) {a : Z → ℂ}
    (ha : ContDiffOn ℝ ∞ a Ω) : SmoothColumnOn Ω (fun z => a z • f z) :=
  fun i => SmoothCoefficientsOn.scale ha (hf i)

private theorem smoothCol_matrix {M : Z → Matrix κ ν ℂ} (hm : ∀ r i,ContDiffOn ℝ ∞ (fun z => M z r i) Ω)
    {f : Z → Col «ι» ν} (hf : SmoothColumnOn Ω f) :
    SmoothColumnOn Ω (fun z => polyApply (constMatrix (M z)) (f z)) := by
  intro a
  apply SmoothCoefficientsOn.sum
  intro i hi
  simpa only [constMatrix,smul_eq_C_mul] using SmoothCoefficientsOn.scale (hm a i) (hf i)

private theorem smoothCol_rankOne {v : Z → ν → ℂ} (hv : ∀ i,ContDiffOn ℝ ∞ (fun z => v z i) Ω)
    {r : Z → Pol «ι»} (hr : SmoothCoefficientsOn Ω r) :
    SmoothColumnOn Ω (fun z => rankOne (v z) (r z)) := by
  intro i
  simpa only [rankOne,smul_eq_C_mul] using SmoothCoefficientsOn.scale (hv i) hr

private theorem smoothCol_diagonal {Q : Z → ℕ → Col «ι» ν → Col «ι» κ}
    (vs : List (Z → Col «ι» ν)) (rows : ∀ f ∈ vs,SmoothColumnOn Ω f) (s : ℕ)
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
def materialCoefficients (Q : Z → ℕ → Col «ι» ν → Col «ι» κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix «ι» (Fin 2) ℂ) (b : Z → ℂ) :
    ℕ → List (Z → Col «ι» ν)
  | 0 => [fun z => rankOne (B z) 1]
  | k+1 =>
    let vs := materialCoefficients Q R L B m U b k
    (fun z => (normalizedParts (Q z) (R z) (L z) (B z) m (U z) (b z) (vs.map (fun f => f z))).2)::vs

@[simp] theorem materialCoefficients_length (Q : Z → ℕ → Col «ι» ν → Col «ι» κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix «ι» (Fin 2) ℂ) (b : Z → ℂ) (j : ℕ) :
    (materialCoefficients Q R L B m U b j).length=j+1 := by induction j <;> simp [materialCoefficients, *]

theorem materialCoefficients_eval (Q : Z → ℕ → Col «ι» ν → Col «ι» κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (U : Z → Matrix «ι» (Fin 2) ℂ) (b : Z → ℂ)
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
theorem materialCoefficients_smooth (S : ℕ) (Q : Z → ℕ → Col «ι» ν → Col «ι» κ)
    (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (hm : 0<m)
    (U : Z → Matrix «ι» (Fin 2) ℂ) (b : Z → ℂ)
    (hQ : ∀ k,0<k → k≤S+1 → ∀ f,SmoothColumnOn Ω f → SmoothColumnOn Ω (fun z => Q z k (f z)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) Ω) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) Ω)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) Ω) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ Ω,∀ u ≤ 3*S+Fintype.card «ι»,∀ v ≤ 3*S+Fintype.card «ι»,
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
local notation "X₀" => EuclideanSpace ℝ «ι»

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
    (z x : X₀) (k : ℕ) (f : Col «ι» ν) (a : κ) :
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
        fderiv ℝ (fun y => q y a j) z (EuclideanSpace.basisFun «ι» ℝ i) := by
  rw [matrixTaylor_eval,rayCoefficient,iteratedFDeriv_one_apply]
  simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_smul,map_smul,Complex.real_smul,
    Complex.ofReal_inv]
  let «D» := fderiv ℝ (fun y => q y a j) z
  have expansion : x=∑ i,x i • EuclideanSpace.basisFun «ι» ℝ i := ((EuclideanSpace.basisFun «ι» ℝ).sum_repr x).symm
  have applied : «D» x=∑ i,(x i:ℂ)*«D» (EuclideanSpace.basisFun «ι» ℝ i) := by
    conv_lhs => rw [expansion]
    simp only [map_sum,map_smul,Complex.real_smul]
  change _*«D» x=_
  rw [applied,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Expand the true first operator on an arbitrary polynomial column.
The two carrier derivatives are never tested solely on the vacuum B. -/
private theorem firstStress_observer (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z x : X₀)
    (car : X₀ → Matrix κ ν ℂ) (dir : «ι» → X₀ → Matrix κ ν ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z) (f : Col «ι» ν) (a : κ) :
    let y := fun i => (x i:ℂ)
    let T := fun i a j => fderiv ℝ (fun y => car y a j) z (EuclideanSpace.basisFun «ι» ℝ i)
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
  have driftEntry (i : «ι») (j : ν) :
      drift T (fun l => dir l z) H i a j = T i a j + ∑ l, H l i * A l j := by
    change T i a j + (∑ l, H l i • dir l z) a j = _
    exact congrArg (fun q : ℂ => T i a j + q)
      (Matrix.sum_apply a j Finset.univ (fun l => H l i • dir l z))
  have readZero (i : «ι») (j : ν) : eval y (matrixTaylor m (dir i) z 0 a j) = A i j :=
    zeroTaylor_eval m (dir i) z x a j
  have readOne (j : ν) : eval y (matrixTaylor m (fun p => Complex.I • car p) z 1 a j) =
      ∑ i,(t⁻¹*y i)*(Complex.I*T i a j) := by
    simpa only [t,y,T,cI,ContinuousLinearMap.smul_apply,smul_eq_mul] using
      oneTaylor_eval m (fun p => Complex.I • car p) z x a j
  simp only [firstStress,polyApply,constMatrix,envelopeRow,linearPhaseRow,
    Pi.add_apply,Pi.smul_apply,Matrix.mulVec,dotProduct,Finset.sum_apply,map_add,map_mul,map_sum,eval_C,eval_X,
    driftEntry,readZero,readOne,smul_eq_mul]
  change (∑ i,(Complex.I*t⁻¹*y i)*(∑ j,(T i a j+(∑ l,H l i*A l j))*v j))+
    (∑ i,t*(∑ j,A i j*dv i j)) = (∑ j,(∑ i,(t⁻¹*y i)*(Complex.I*T i a j))*v j)+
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
theorem observedTail_three_matrices (m : ℝ) (d : {r:ℝ // 0<r}) (H : Matrix «ι» «ι» ℂ) (z x : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : «ι» → X₀ → Matrix κ ν ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z) (a : κ) (f : Col «ι» ν) :
    let y := fun i => (x i:ℂ)
    let v := fun j => eval y (f j)
    let e := fun i j => envelopeRow m H i (f j)
    let A := fun k => (matrixTail m (fun p => Complex.I • car p) z x d k *ᵥ v) a
    let «D» := fun k => ∑ i,(matrixTail m (dir i) z x d k *ᵥ (fun j => eval y (e i j))) a
    let G := fun k => (matrixTail m conn z x d k *ᵥ v) a
    let P := stressOperators m H z car conn dir
    let q := fun f => observedStress m d H z x car conn dir f a
    ∀ k,observedTail ((d:ℝ):ℂ) q (fun k f => eval y (P k f a)) k f =
      shiftedRemainder ((d:ℝ):ℂ) A «D» G k := by
  intro y v e A «D» G P q
  let ca := fun k => eval y (polyApply (matrixTaylor m (fun p => Complex.I • car p) z k) f a)
  let cv := fun k => ∑ i,eval y (polyApply (matrixTaylor m (dir i) z k) (e i) a)
  let cg := fun k => eval y (polyApply (matrixTaylor m conn z k) f a)
  let delta : ℂ := (d:ℝ)
  have ha k : A k=ca k+delta*A (k+1) := matrixTail_mulVec m d d.property.ne' _ z x k f a
  have hv k : «D» k=cv k+delta*«D» (k+1) := by
    have detail := fun i => matrixTail_mulVec m d d.property.ne' (dir i) z x k (e i) a
    simpa only [«D»,cv,delta,← Finset.sum_add_distrib,Finset.mul_sum] using
      Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => detail i)
  have hg k : G k=cg k+delta*G (k+1) := matrixTail_mulVec m d d.property.ne' conn z x k f a
  have coeff (k : ℕ) : eval y (P k f a)=shiftedCoefficient ca cv cg k := by
    match k with
    | 0 =>
      simp only [P,stressOperators,shiftedCoefficient,ca,polyApply,constMatrix,Matrix.mulVec,dotProduct,
        map_sum,map_mul,eval_C]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [y]
      rw [zeroTaylor_eval m (fun p => Complex.I • car p) z x a j]
    | 1 => exact firstStress_observer m H z x car dir reg f a
    | k+2 => simp only [P,stressOperators,higherStress,shiftedCoefficient,ca,cv,cg,e,
        Pi.add_apply,Finset.sum_apply,map_add,map_sum]
  have zero : q f=shiftedRemainder delta A «D» G 0 := by
    simp only [q,observedStress,shiftedRemainder,A,«D»,G,matrixTail_zero,Matrix.smul_mulVec,
      Pi.smul_apply,smul_eq_mul,y,v,e,delta]
  intro k
  induction k with
  | zero => simpa only [observedTail,pow_zero,inv_one,Finset.range_zero,Finset.sum_empty,sub_zero,one_mul] using zero
  | succ k ih =>
    have lhs := observedTail_step delta (Complex.ofReal_ne_zero.mpr d.property.ne') q
      (fun k f => eval y (P k f a)) k f
    have rhs := shiftedRemainder_step delta A «D» G ca cv cg ha hv hg k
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
    simpa only [one_mul,one_smul,norm_iteratedFDeriv_zero,matrixTail_zero,pow_zero,mul_one,smul_smul,v] using atx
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
    (H : Matrix «ι» «ι» ℂ) (z x : X₀) (car conn : X₀ → Matrix κ ν ℂ) (dir : «ι» → X₀ → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (s j : ℕ) (C₀ F : ℝ) (hc : 0≤C₀) (hf : 0≤F) (f : Col «ι» ν) :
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
          (((Fintype.card «ι»:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*radius^(s+1)*F) := by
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
  let «D» := fun k => ∑ i,(matrixTail m (dir i) z x d k *ᵥ ve i) a
  let G := fun k => (matrixTail m conn z x d k *ᵥ v) a
  have hA : (b:ℝ)^(s+j)*‖A (s+1)‖≤value := estimate _ _ _ le_rfl principal v fprice
  have hD : (b:ℝ)^(s+j)*‖«D» s‖≤(Fintype.card «ι»:ℝ)*value := calc
    _ ≤ (b:ℝ)^(s+j)*∑ i,‖(matrixTail m (dir i) z x d s *ᵥ ve i) a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg b.property.le _)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => estimate (dir i) _ _ (by omega) (dirs i) (ve i) (eprice i))
  have hG : (b:ℝ)^(max 1 s+j)*‖G (s-1)‖≤value := estimate _ _ _ (by omega) gamma v fprice
  have identity := observedTail_three_matrices m d H z x car conn dir regular a f (s+1)
  rw [identity]
  change (b:ℝ)^(s+j)*‖shiftedRemainder ((d:ℝ):ℂ) A «D» G (s+1)‖ ≤ _
  let g := if s=0 then ((d:ℝ):ℂ)*G 0 else G (s-1)
  have shift : shiftedRemainder ((d:ℝ):ℂ) A «D» G (s+1)=A (s+1)+«D» s+g := by
    cases s <;> simp [g,shiftedRemainder]
  have eg : (b:ℝ)^(s+j)*‖g‖≤value := by
    by_cases h : s=0
    · subst s
      simp only [g,if_pos rfl,Nat.zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos d.property]
      simp only [max_eq_left (Nat.zero_le 1),Nat.zero_sub,pow_add,pow_one] at hG
      calc
        _ ≤ (b:ℝ)^j*((b:ℝ)*‖G 0‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right small (norm_nonneg _)) (pow_nonneg b.property.le _)
        _ = ((b:ℝ)*(b:ℝ)^j)*‖G 0‖ := by ring
        _ ≤ _ := hG
    · simpa only [g,if_neg h,max_eq_right (Nat.one_le_iff_ne_zero.mpr h)] using hG
  have triangle : ‖A (s+1)+«D» s+g‖ ≤ ‖A (s+1)‖+‖«D» s‖+‖g‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [shift]
  calc
    _ ≤ (b:ℝ)^(s+j)*(‖A (s+1)‖+‖«D» s‖+‖g‖) := mul_le_mul_of_nonneg_left triangle (pow_nonneg b.property.le _)
    _ ≤ value+(Fintype.card «ι»:ℝ)*value+value := by simpa only [mul_add] using add_le_add (add_le_add hA hD) eg
    _ = _ := by dsimp only [value,U]; ring

end ObserverTails

section CompactColumnPrice

/-- A single monomial bound valid on all of the normalized Gaussian
space. Its exponent is the total degree, without any dependence on the
number of directions in the monomial. -/
theorem polynomial_box_price («D» : ℕ) (f : Pol «ι») (degree : f.totalDegree≤«D») (fee : ℝ) (hfee : 0≤fee)
    (coeff : ∀ v : «ι» → Fin («D»+1),‖f.coeff (CriticalEmbedding.Endpoint.boundedMomentExponent «D» v)‖≤fee)
    (x : EuclideanSpace ℝ «ι») :
    ‖eval (fun i => (x i:ℂ)) f‖ ≤ (Fintype.card («ι» → Fin («D»+1)):ℝ)*fee*(1+‖x‖)^«D» := by
  let box := (Finset.univ : Finset («ι» → Fin («D»+1))).image (CriticalEmbedding.Endpoint.boundedMomentExponent «D»)
  have label (e : «ι» →₀ ℕ) (he : e ∈ f.support) :
      ∃ v : «ι» → Fin («D»+1),CriticalEmbedding.Endpoint.boundedMomentExponent «D» v = e := by
    let v (i : «ι») : Fin («D»+1) := ⟨e i,Nat.lt_succ_of_le ((monomial_le_degreeOf i he).trans
      ((degreeOf_le_totalDegree f i).trans degree))⟩
    exact ⟨v,Finsupp.ext fun i => CriticalEmbedding.Endpoint.boundedMomentExponent_apply «D» v i⟩
  have card : f.support.card ≤ Fintype.card («ι» → Fin («D»+1)) := by
    apply (Finset.card_le_card (show f.support ⊆ box from ?_)).trans
    · exact Finset.card_image_le.trans_eq Finset.card_univ
    · intro e he
      obtain ⟨v,hv⟩ := label e he
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,hv⟩
  have P : 1≤1+‖x‖ := by linarith [norm_nonneg x]
  have term (e : «ι» →₀ ℕ) (he : e ∈ f.support) :
      ‖f.coeff e*∏ i,(x i:ℂ)^e i‖ ≤ fee*(1+‖x‖)^«D» := by
    obtain ⟨v,hv⟩ := label e he
    rw [norm_mul,norm_prod]
    apply mul_le_mul (hv ▸ coeff v) _ (Finset.prod_nonneg (fun i _ => norm_nonneg _)) hfee
    have deg : (∑ i,e i) ≤ «D» := by
      have bound := (le_totalDegree he).trans degree
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at bound
    calc
      _ ≤ ∏ i,(1+‖x‖)^e i := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_pow,Complex.norm_real]
        exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le x i).trans (by linarith)) _)
      _ = (1+‖x‖)^(∑ i,e i) := (Finset.prod_pow_eq_pow_sum ..)
      _ ≤ _ := pow_le_pow_right₀ P deg
  rw [eval_eq']
  calc
    _ ≤ ∑ e ∈ f.support,‖f.coeff e*∏ i,(x i:ℂ)^e i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ f.support,fee*(1+‖x‖)^«D» := Finset.sum_le_sum term
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [← mul_assoc]
      gcongr

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}

/-- Pointwise spatial evaluation can grow polynomially in x, but its
price was selected over a compact material set, not over physical
observers or late widths. The same finite table pays the coordinate
Christoffel-envelope derivatives appearing in the differential row. -/
theorem compact_polynomial_column_price (K : Set Z) (compact : IsCompact K)
    (data : List (Z → Col «ι» ν)) (H : Z → Matrix «ι» «ι» ℂ) (m : ℝ) («D» : ℕ)
    (smooth : ∀ f ∈ data,SmoothColumnOn K f)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) :
    ∃ C : ℝ,0≤C ∧ ∀ f ∈ data,∀ z ∈ K,RowDegree «D» (f z) → ∀ x : EuclideanSpace ℝ «ι»,∀ j,
      ‖eval (fun i => (x i:ℂ)) (f z j)‖ ≤ C*(1+‖x‖)^(«D»+1) ∧
      ∀ t,‖eval (fun i => (x i:ℂ)) (envelopeRow m (H z) t (f z j))‖ ≤ C*(1+‖x‖)^(«D»+1) := by
  classical
  let raw (f : Z → Col «ι» ν) (a : Option «ι») (j : ν) (z : Z) := match a with
    | none => f z j
    | some i => envelopeRow m (H z) i (f z j)
  have reg (f : Z → Col «ι» ν) (hf : f ∈ data) (a : Option «ι») (j : ν) :
      SmoothCoefficientsOn K (raw f a j) := by
    cases a with
    | none => exact smooth f hf j
    | some i =>
      have linear : SmoothCoefficientsOn K (fun z => linearPhaseRow (H z i)) := by
        apply SmoothCoefficientsOn.sum
        intro t _
        simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hH i t) (SmoothCoefficientsOn.const (X t : Pol «ι»))
      have frow := smooth f hf j
      exact ((SmoothCoefficientsOn.const (C (Real.sqrt (2*m):ℂ))).mul (frow.partialDerivative i)).add
        (((SmoothCoefficientsOn.const (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹))).mul linear).mul frow)
  let idx := Fin data.length × Option «ι» × ν × («ι» → Fin («D»+2))
  let fee (t : idx) (z : Z) :=
    ‖(raw data[t.1] t.2.1 t.2.2.1 z).coeff (CriticalEmbedding.Endpoint.boundedMomentExponent («D»+1) t.2.2.2)‖
  have bounded (t : idx) : ∃ C : ℝ,∀ z ∈ K,fee t z≤C := by
    obtain ⟨C,hC⟩ := compact.bddAbove_image ((reg data[t.1] (List.getElem_mem ..) _ _ _).continuousOn.norm)
    exact ⟨C,fun z hz => hC ⟨z,hz,rfl⟩⟩
  choose C hC using bounded
  let A := ∑ t : idx,max 0 (C t)
  have pos : 0≤A := Finset.sum_nonneg (fun _ _ => le_max_left ..)
  have cap (t : idx) (z : Z) (hz : z ∈ K) : fee t z ≤ A := (hC t z hz).trans
    ((le_max_right _ _).trans (Finset.single_le_sum (f:=fun t => max 0 (C t)) (fun _ _ => le_max_left ..) (Finset.mem_univ t)))
  refine ⟨(Fintype.card («ι» → Fin («D»+2)):ℝ)*A,mul_nonneg (Nat.cast_nonneg _) pos,?_⟩
  intro f hf z hz degree x j
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hf
  let p : Fin data.length := ⟨i,hi⟩
  have h (a : Option «ι») (hd : (raw f a j z).totalDegree≤«D»+1) :=
    polynomial_box_price («D»+1) (raw f a j z) hd A pos (fun v => by
      have hget : data[p] = f := eq
      rw [← hget]
      exact cap (p,a,j,v) z hz) x
  exact ⟨h none ((degree j).trans (Nat.le_succ _)),
    fun t => h (some t) (envelopeRow_degree m (H z) t (degree j))⟩

end CompactColumnPrice

section SumOverCoefficients
local notation "X₀" => EuclideanSpace ℝ «ι»

/-- Sum the true row after the preceding coefficient cancellations.
The inputs are prices for the raw three matrix groups on the actual
segment and for the normalized polynomial amplitudes. No estimate on a
combined Taylor remainder or on a final projected strain is an input. -/
theorem finite_observer_stress_price (S : ℕ) (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z x : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : «ι» → X₀ → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b) (w : {r:ℝ // 0≤r})
    (C₀ F : ℝ) (hc : 0≤C₀) (hf : 0≤F) (vs : List (Col «ι» ν)) (len : vs.length=S+1) :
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
        (((Fintype.card «ι»:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)) := by
  intro P Y y cancel carFee dirFee connFee amp a q
  let t : ℂ := (d:ℝ)
  let tails := observedTail t q (fun k f => eval y (P k f a))
  let cap := (((Fintype.card «ι»:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)
  have bound (xs : List (Col «ι» ν)) (s : ℕ) (hl : s+xs.length = S+1)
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
      have lin (p : Pol «ι») : ‖eval y (r • p)‖=(b:ℝ)^rest.length*‖eval y p‖ := by
        rw [smul_eq_C_mul,map_mul,eval_C,norm_mul,abs]
      have fp (j : ν) : (b:ℝ)^rest.length*‖eval y (f j)‖≤F := by
        simpa only [Pi.smul_apply,lin] using (fee j).1
      have ep (i : «ι») (j : ν) : (b:ℝ)^rest.length*‖eval y (envelopeRow m H i (f j))‖≤F := by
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
  have pos : 0≤(w:ℝ)*((d:ℝ)/(b:ℝ))^S := mul_nonneg w.property (pow_nonneg (div_nonneg d.property.le b.property.le) _)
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
def materialStressOperator (m : ℝ) (H : Matrix «ι» «ι» ℂ) (drift₁ dir₁ : «ι» → Matrix κ ν ℂ)
    (a g : ℕ → Matrix κ ν (Pol «ι»)) (v : ℕ → «ι» → Matrix κ ν (Pol «ι»)) :
    ℕ → Col «ι» ν → Col «ι» κ
  | 0 => fun _ => 0
  | 1 => fun f =>
    let t : ℂ := Real.sqrt (2*m)
    (∑ i,(C (Complex.I*t⁻¹)*X i) • polyApply (constMatrix (drift₁ i)) f)+
      ∑ i,(C t : Pol «ι») • polyApply (constMatrix (dir₁ i)) (fun j => pderiv i (f j))
  | s+2 => fun f => polyApply (a s) f+(∑ i,polyApply (v s i) (fun j => envelopeRow m H i (f j)))+polyApply (g s) f

/-- On every physical member of the table, the material operator is
the actual stress operator times its exact specified buffer power. -/
theorem materialStressOperator_physical (m : ℝ) (H : Matrix «ι» «ι» ℂ) (z : EuclideanSpace ℝ «ι»)
    (car conn : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) (dir : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ) (b : ℂ)
    (k : ℕ) (hk : 0<k) (f : Col «ι» ν) :
    let T := fun i a j => fderiv ℝ (fun y => car y a j) z (EuclideanSpace.basisFun «ι» ℝ i)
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
      show s+2-1=s+1 by omega,polyApply,Matrix.smul_mulVec,Finset.smul_sum,smul_add]

private theorem smoothCol_polyApply {A : Z → Matrix κ ν (Pol «ι»)}
    (hA : ∀ a i,SmoothCoefficientsOn K (fun z => A z a i))
    {f : Z → Col «ι» ν} (hf : SmoothColumnOn K f) :
    SmoothColumnOn K (fun z => polyApply (A z) (f z)) := by
  intro a
  exact SmoothCoefficientsOn.sum Finset.univ _ (fun i _ => (hA a i).mul (hf i))

theorem materialStressOperator_smooth (m : ℝ) (H : Z → Matrix «ι» «ι» ℂ)
    («D» V : Z → «ι» → Matrix κ ν ℂ) (A G : Z → ℕ → Matrix κ ν (Pol «ι»))
    (T : Z → ℕ → «ι» → Matrix κ ν (Pol «ι»)) (N : ℕ)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K)
    (hD : ∀ i a j,ContDiffOn ℝ ∞ (fun z => «D» z i a j) K)
    (hV : ∀ i a j,ContDiffOn ℝ ∞ (fun z => V z i a j) K)
    (hA : ∀ s,s+2≤N → ∀ a j,SmoothCoefficientsOn K (fun z => A z s a j))
    (hG : ∀ s,s+2≤N → ∀ a j,SmoothCoefficientsOn K (fun z => G z s a j))
    (hT : ∀ s,s+2≤N → ∀ i a j,SmoothCoefficientsOn K (fun z => T z s i a j))
    (k : ℕ) (hk : k≤N) (f : Z → Col «ι» ν) (hf : SmoothColumnOn K f) :
    SmoothColumnOn K (fun z => materialStressOperator m (H z) («D» z) (V z) (A z) (G z) (T z) k (f z)) := by
  match k with
  | 0 => exact smoothCol_zero (Ω := K) («ι» := «ι») (ν := κ)
  | 1 =>
    simp only [materialStressOperator]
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
    simp only [materialStressOperator]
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
      simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hH i l) (SmoothCoefficientsOn.const (X l : Pol «ι»))
    exact ((SmoothCoefficientsOn.const _).mul ((hf j).partialDerivative i)).add
      (((SmoothCoefficientsOn.const _).mul row).mul (hf j))

private theorem normalized_degree (xs : List (Col «ι» ν)) (grade : GradedCoefficients xs) (b : ℂ)
    (f : Col «ι» ν) (mem : f ∈ normalizeHistory b xs) : RowDegree (3*(xs.length-1)) f := by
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
    (Q : Z → ℕ → Col «ι» ν → Col «ι» κ) (R : Z → Matrix ν κ ℂ) (L : Z → Matrix (Fin 2) κ ℂ)
    (B : Z → ν → ℂ) (m : ℝ) (hm : 0<m) (U : Z → Matrix «ι» (Fin 2) ℂ)
    (b : Z → ℂ) (H : Z → Matrix «ι» «ι» ℂ)
    (hQ : ∀ k,0<k → k≤S+1 → ∀ f,SmoothColumnOn K f → SmoothColumnOn K (fun z => Q z k (f z)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) (hb : ContDiffOn ℝ ∞ b K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ u ≤ 3*S+Fintype.card «ι»,∀ v ≤ 3*S+Fintype.card «ι»,
      ((u:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((v:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ C : ℝ,0≤C ∧ ∀ z ∈ K,∀ p ∈ normalizedCoefficients (Q z) (R z) (L z) (B z) m (U z) (b z) S,
      RowDegree (3*S) p → ∀ x : EuclideanSpace ℝ «ι»,∀ j,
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

private theorem coefficientRow_congr (Q Q' : ℕ → Col «ι» ν → Col «ι» κ)
    (s : ℕ) (vs : List (Col «ι» ν)) (eq : ∀ k,s≤k → k<s+vs.length → Q k=Q' k) :
    coefficientRow Q s vs=coefficientRow Q' s vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons f vs ih =>
    simp only [coefficientRow]
    rw [eq s le_rfl (by simp),ih (s+1) (fun k l h => eq k (by omega) (by simp only [List.length_cons]; omega))]

theorem normalizedCoefficients_congr (Q Q' : ℕ → Col «ι» ν → Col «ι» κ) (R : Matrix ν κ ℂ)
    (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ)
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
theorem prepaid_chirped_stress_price (S : ℕ) (m : ℝ) (H : Matrix «ι» «ι» ℂ)
    (z x : EuclideanSpace ℝ «ι») (car conn : EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (dir : «ι» → EuclideanSpace ℝ «ι» → Matrix κ ν ℂ)
    (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (Q : ℕ → Col «ι» ν → Col «ι» κ) (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (U : Matrix «ι» (Fin 2) ℂ) (d b : {r:ℝ // 0<r}) (small : (d:ℝ)≤b)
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
        (((Fintype.card «ι»:ℝ)+2)*(Fintype.card ν:ℝ))*(C₀*(1+‖Y‖)^(S+1)*F)) := by
  intro P M vs Y y F material amplitude grade canceled ca di ga
  have length : vs.length=S+1 := transportCoefficients_length P M L B m U S R
  have eq := normalizedCoefficients_congr Q (normalizedOperator ((b:ℝ):ℂ) P) R L B m U ((b:ℝ):ℂ) S material
  rw [normalizedCoefficients_eq_raw P (fun k a f => stressOperators_scale m H z car conn dir k a f) R M] at eq
  have waves f (mem : f ∈ normalizeHistory ((b:ℝ):ℂ) vs) :
      ∀ j,‖eval y (f j)‖≤F ∧ ∀ i,‖eval y (envelopeRow m H i (f j))‖≤F := by
    have degree := normalized_degree vs grade ((b:ℝ):ℂ) f mem
    rw [length,Nat.add_sub_cancel] at degree
    exact amplitude f (by rw [eq]; exact mem) degree
  exact finite_observer_stress_price S m H z x car conn dir regular d b small w C₀ F hc
    (mul_nonneg hc' (pow_nonneg (by positivity) _)) vs length canceled ca di ga waves

/-!
## Spatial derivatives of the uncancelled stress

The integral form of the remainder differentiates the source, not the
pointwise estimate. The tensor in the integrand is the actual derivative
of the corresponding carrier, directional, or connection matrix.
-/
section SpatialRemainderJets
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.Phase1 GlobalEmbedding.Paper MeasureTheory GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ}
local notation "X₀" => E n
local notation "Pos" => {t : ℝ // 0<t}
def rayUnit : Pos := ⟨1,zero_lt_one⟩

/-- A pointwise observer budget includes every genuine spatial derivative
through J, with the open neighborhood used solely for differentiability. -/
abbrev SpatialObserverJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (x : X₀) (f : X₀ → V) (C : ℝ) :=
  ForcingJet J rayUnit univ {x} f C

private theorem atJet_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : ℕ) (x : X₀)
    (f : X₀ → V) (C : ℝ) :
    SpatialObserverJet J x f C ↔ ContDiff ℝ ∞ f ∧ 0≤C ∧ ∀ k≤J,‖iteratedFDeriv ℝ k f x‖≤C := by
  constructor
  · intro h
    exact ⟨contDiffOn_univ.mp h.smooth,h.budget.2.1,fun k hk => by
      simpa only [rayUnit,one_pow,one_mul] using h.budget.2.2 k hk x (mem_singleton x)⟩
  · rintro ⟨sf,hC,fee⟩
    refine ⟨sf.contDiffOn,sf.contDiffOn.of_le (by simp),hC,?_⟩
    intro k hk z hz
    have eq : z=x := Set.mem_singleton_iff.mp hz
    subst z
    simpa only [rayUnit,one_pow,one_mul] using fee k hk

private theorem atJet_identity (J : ℕ) (x : X₀) :
    SpatialObserverJet J x (fun y : X₀ => y) (1+‖x‖) := by
  apply (atJet_iff ..).2
  refine ⟨contDiff_id,by positivity,?_⟩
  intro k _
  match k with
  | 0 => simp only [norm_iteratedFDeriv_zero]; linarith
  | 1 =>
    rw [norm_iteratedFDeriv_one,fderiv_fun_id]
    exact ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg x])
  | k+2 =>
    have constant : fderiv ℝ (id : X₀ → X₀) = fun _ => ContinuousLinearMap.id ℝ X₀ :=
      funext fun _ => fderiv_id
    change ‖iteratedFDeriv ℝ ((k+1)+1) (id : X₀ → X₀) x‖≤_
    rw [← norm_iteratedFDeriv_fderiv,constant,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) _,Pi.zero_apply,norm_zero]
    positivity

private theorem atJet_realScale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : ℕ} {x : X₀} {f : X₀ → V} {C : ℝ} (a : ℝ) (h : SpatialObserverJet J x f C) :
    SpatialObserverJet J x (fun y => a • f y) (|a| * C) := ForcingJet.scale isOpen_univ (subset_univ _) a h

private theorem atJet_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {x : X₀} {f : X₀ → V} {C : ℝ}
    (L : V →L[ℝ] W) (one : ‖L‖≤1) (h : SpatialObserverJet J x f C) : SpatialObserverJet J x (L ∘ f) C :=
  (ForcingJet.linear isOpen_univ (subset_univ _) L h).increase
    (mul_le_of_le_one_left h.budget.2.1 one)
private theorem atJet_isometry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {x : X₀} {f : X₀ → V} {C : ℝ}
    (e : V ≃ₗᵢ[ℝ] W) (h : SpatialObserverJet J x f C) :
    SpatialObserverJet J x (e ∘ f) C := by
  obtain ⟨reg,hC,price⟩ := (atJet_iff ..).1 h
  apply (atJet_iff ..).2
  refine ⟨e.contDiff.comp reg,hC,?_⟩
  intro k hk
  exact (e.norm_iteratedFDeriv_comp_left f x k).le.trans (price k hk)

set_option maxHeartbeats 1000000 in
private theorem atJet_operator {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℕ} {x : X₀} {A : X₀ → V →L[ℝ] W}
    {f : X₀ → V} {C F : ℝ} (a : SpatialObserverJet J x A C) (v : SpatialObserverJet J x f F) :
    SpatialObserverJet J x (fun y => A y (f y)) ((2:ℝ)^J*C*F) :=
  ForcingJet.bilinear (V := V →L[ℝ] W) (P := V) (Q := W) (f := A) (v := f)
    isOpen_univ (subset_univ _) (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le a v

/-- Successively apply the tensor to its k actual arguments. This proves
the polynomial-in-direction loss for all J spatial derivatives with
no componentwise polarization identity. -/
theorem spatial_diagonal_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : ℕ) (x : X₀) (v : X₀ → X₀) {P : ℝ} (vp : SpatialObserverJet J x v P)
    (s : ℕ) (T : X₀ → X₀ [×s]→L[ℝ] V) {C : ℝ} (tp : SpatialObserverJet J x T C) :
    SpatialObserverJet J x (fun y => T y (fun _ => v y)) (C*((2:ℝ)^J*P)^s) := by
  induction s generalizing C with
  | zero =>
    let ev := (continuousMultilinearCurryFin0 ℝ X₀ V).toContinuousLinearEquiv.toContinuousLinearMap
    have one : ‖ev‖≤1 := (continuousMultilinearCurryFin0 ℝ X₀ V).toLinearIsometry.norm_toContinuousLinearMap_le
    have p := atJet_linear ev one tp
    simp only [pow_zero,mul_one]
    apply ForcingJet.congr isOpen_univ (subset_univ _) p
    intro y _
    change T y _ = T y 0
    exact congrArg (T y) (Subsingleton.elim _ _)
  | succ s ih =>
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s+1) => X₀) V
    have transformed := atJet_isometry (V := X₀ [×(s+1)]→L[ℝ] V)
      (W := X₀ →L[ℝ] X₀ [×s]→L[ℝ] V) (f := T) curry tp
    have curried := atJet_operator transformed vp
    have evaluated := ih (fun y => curry (T y) (v y)) curried
    apply ForcingJet.congr isOpen_univ (subset_univ _) (evaluated.increase (le_of_eq (by rw [pow_succ]; ring)))
    intro y _
    change T y _ = T y (Fin.cons (v y) (fun _ => v y))
    apply congrArg (T y)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Derivatives hitting the s-th physical tensor gain one factor of the
actual affine dilation t*d*l. Their only raw demand is order s+k at
z+t*d*l*x. -/
theorem affine_source_tensor_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J s beta : ℕ) (q : X₀ → V) (sq : ContDiff ℝ ∞ q) (z x : X₀)
    (d b : Pos) (small : (d:ℝ)≤b) (l t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (C : ℝ) (hC : 0≤C)
    (raw : ∀ k≤J,(b:ℝ)^(beta+k)*‖iteratedFDeriv ℝ (s+k) q (z+(t*(d:ℝ)*l) • x)‖≤C) :
    SpatialObserverJet J x (fun y => (b:ℝ)^beta • iteratedFDeriv ℝ s q (z+(t*(d:ℝ)*l) • y))
      (C*(max 1 |l|)^J) := by
  let L := (t*(d:ℝ)*l) • ContinuousLinearMap.id ℝ X₀
  let F := iteratedFDeriv ℝ s q
  have regular : ContDiff ℝ ∞ F := sq.iteratedFDeriv_right (by simp)
  have smooth : ContDiff ℝ ∞ (fun y : X₀ => F (z+L y)) := regular.comp (contDiff_const.add L.contDiff)
  obtain ⟨hlo,hhi⟩ := ht
  let θ := max 1 |l|
  have hθ : 1≤θ := le_max_left .. 
  have hL : ‖L‖≤(b:ℝ)*θ := calc
    _ ≤ |t*(d:ℝ)*l| * 1 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_one,abs_mul,abs_mul,abs_of_nonneg hlo,abs_of_pos d.property]
      exact mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr hhi) d.property.le] :
        t*(d:ℝ)≤(b:ℝ)) (le_max_right ..) (abs_nonneg _) b.property.le
  apply (atJet_iff ..).2
  refine ⟨smooth.const_smul _,mul_nonneg hC (pow_nonneg (zero_le_one.trans hθ) _),?_⟩
  intro k hk
  have sc := iteratedFDeriv_const_smul_apply' ((smooth.contDiffAt (x:=x)).of_le (show (k:ℕ∞ω)≤∞ by simp)) (a:=(b:ℝ)^beta)
  change ‖iteratedFDeriv ℝ k (fun y => (b:ℝ)^beta • F (z+L y)) x‖ ≤ _
  rw [sc,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg b.property.le _),
    material_affine_slice_jet F regular z L x k]
  have op := (iteratedFDeriv ℝ k F (z+L x)).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at op
  calc
    _ ≤ (b:ℝ)^beta*(‖iteratedFDeriv ℝ k F (z+L x)‖*((b:ℝ)*θ)^k) :=
      mul_le_mul_of_nonneg_left (op.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _))) (pow_nonneg b.property.le _)
    _ = ((b:ℝ)^(beta+k)*‖iteratedFDeriv ℝ (s+k) q (z+(t*(d:ℝ)*l) • x)‖)*θ^k := by
      simp only [F,material_jet_tower_norm,L,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
        pow_add,mul_pow]
      rw [Nat.add_comm k s]
      ring
    _ ≤ C*θ^J := mul_le_mul (raw k hk) (pow_le_pow_right₀ hθ hk) (pow_nonneg (zero_le_one.trans hθ) _) hC

private abbrev RayParameter := Icc (0:ℝ) 1

private def segmentLaw : Measure RayParameter := Measure.comap Subtype.val volume

private theorem segmentLaw_mass : segmentLaw univ=1 := by
  rw [segmentLaw,comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,Subtype.range_coe,
    Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure segmentLaw := ⟨by rw [segmentLaw_mass]; simp⟩

private def rayObservation (J : ℕ) (F : ℝ × X₀ → ℂ) (sf : ContDiff ℝ ∞ F) :
    NativeMeanObservation RayParameter X₀ ℂ J where
  domain := univ
  openDomain := isOpen_univ
  window := ∅
  compact := isCompact_empty
  inside := empty_subset _
  field := fun t y => F (t.val,y)
  regular := fun _ => (sf.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  joint := fun k _ =>
    ((spatial_slice_jet_continuous F sf k).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).continuousOn

private theorem rayObservation_mean (J : ℕ) (F : ℝ × X₀ → ℂ) (sf : ContDiff ℝ ∞ F) :
    (rayObservation J F sf).mean segmentLaw = fun y => ∫ t in (0:ℝ)..1,F (t,y) := by
  funext y
  change (∫ t : RayParameter,F (t.val,y) ∂(Measure.comap Subtype.val volume))=_
  rw [integral_subtype_comap measurableSet_Icc (fun t => F (t,y)),integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- Differentiate the genuine ray integral with its one-dimensional probability
measure. The input controls the integrand separately at each physical ray
parameter and each derivative order. -/
theorem segment_average_spatial_jet (J : ℕ) (x : X₀) (F : ℝ × X₀ → ℂ)
    (sf : ContDiff ℝ ∞ F) (C : ℝ) (hc : 0≤C)
    (paid : ∀ t ∈ Icc (0:ℝ) 1,SpatialObserverJet J x (fun y => F (t,y)) C) :
    SpatialObserverJet J x (fun y => ∫ t in (0:ℝ)..1,F (t,y)) C := by
  apply (atJet_iff ..).2
  refine ⟨contDiff_infty.mpr (fun k => ?_),hc,?_⟩
  · rw [← rayObservation_mean k F sf]
    exact contDiffOn_univ.mp ((rayObservation k F sf).mean_regular segmentLaw)
  · intro k hk
    let A := rayObservation J F sf
    rw [← rayObservation_mean J F sf,A.mean_jet segmentLaw k (by omega) (show x∈A.domain from mem_univ _)]
    have h := norm_integral_le_of_norm_le_const (μ:=segmentLaw) (f:=A.jet k x)
      (Filter.Eventually.of_forall (fun t => ((atJet_iff ..).1 (paid t.val t.property)).2.2 k hk))
    simpa only [Measure.real,segmentLaw_mass,ENNReal.toReal_one,mul_one] using h

private theorem diagonal_smooth {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : T → X₀) (sv : ContDiff ℝ ∞ v) (k : ℕ)
    (f : T → X₀ [×k]→L[ℝ] V) (sf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => f y (fun _ => v y)) := by
  induction k with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ X₀ V).toContinuousLinearEquiv.contDiff.comp sf
    apply contDiffOn_univ.mp
    apply h.contDiffOn.congr
    intro y _
    change f y _ = f y 0
    exact congrArg (f y) (Subsingleton.elim _ _)
  | succ k ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => X₀) V
    have h := ih _ ((L.toContinuousLinearEquiv.contDiff.comp sf).clm_apply sv)
    apply contDiffOn_univ.mp
    apply h.contDiffOn.congr
    intro y _
    change f y _ = f y (Fin.cons (v y) (fun _ => v y))
    apply congrArg (f y)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The width power has already been removed from every direction argument;
no inverse power of d multiplies the derivatives of the integrand. -/
def spatialRayIntegrand (k : ℕ) (q : X₀ → ℂ) (z : X₀) (d l : ℝ) (p : ℝ × X₀) : ℂ :=
  (1-p.1)^k • iteratedFDeriv ℝ (k+1) q (z+(p.1*d*l) • p.2) (fun _ => l • p.2)

theorem spatialRayIntegrand_smooth (k : ℕ) (q : X₀ → ℂ) (sq : ContDiff ℝ ∞ q)
    (z : X₀) (d l : ℝ) : ContDiff ℝ ∞ (spatialRayIntegrand k q z d l) := by
  have arg : ContDiff ℝ ∞ (fun p : ℝ × X₀ => z+(p.1*d*l) • p.2) :=
    contDiff_const.add (((contDiff_fst.mul contDiff_const).mul contDiff_const).smul contDiff_snd)
  exact ((contDiff_const.sub contDiff_fst).pow k).smul (diagonal_smooth _ (contDiff_snd.const_smul l)
    (k+1) _ ((sq.iteratedFDeriv_right (m:=∞) (i:=k+1) (by simp)).comp arg))

/-- Signed integral formula for the very entry subtracted in the recursion.
Both evaluations use the same center, material matrix, and observer direction. -/
theorem matrixTail_eq_spatial_integral (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀)
    (d : Pos) (k : ℕ) (a : κ) (j : ν)
    (reg : ∀ t ∈ Icc (0:ℝ) 1,ContDiffAt ℝ (k+1) (fun y => q y a j)
      (z+t • ((d:ℝ) • ((Real.sqrt (2*m))⁻¹ • x)))) :
    matrixTail m q z x d (k+1) a j = (k.factorial:ℝ)⁻¹ •
      ∫ t in (0:ℝ)..1,spatialRayIntegrand k (fun y => q y a j) z d (Real.sqrt (2*m))⁻¹ (t,x) := by
  let l := (Real.sqrt (2*m))⁻¹
  let v := l • x
  let g := fun y => q y a j
  let F := spatialRayIntegrand k g z d l
  have line := map_add_eq_sum_add_integral_iteratedFDeriv reg
  change g (z+(d:ℝ) • v) = frechetTaylor g k z ((d:ℝ) • v) +
    (k.factorial:ℝ)⁻¹ • ∫ t in (0:ℝ)..1,(1-t)^k • iteratedFDeriv ℝ (k+1) g
      (z+t • ((d:ℝ) • v)) (fun _ => (d:ℝ) • v) at line
  have scale (t : ℝ) :
      (1-t)^k • iteratedFDeriv ℝ (k+1) g (z+t • ((d:ℝ) • v)) (fun _ => (d:ℝ) • v) =
      (d:ℝ)^(k+1) • F (t,x) := by
    let T := iteratedFDeriv ℝ (k+1) g (z+t • ((d:ℝ) • v))
    have e := T.toMultilinearMap.map_smul_univ (fun _ : Fin (k+1) => (d:ℝ)) (fun _ => v)
    change T (fun _ => (d:ℝ) • v)=_ at e
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
    change (1-t)^k • T (fun _ => (d:ℝ) • v)=_
    rw [e,smul_comm]
    dsimp only [T,F,spatialRayIntegrand,v]
    simp only [smul_smul,mul_assoc] <;> rfl
  simp_rw [scale] at line
  rw [intervalIntegral.integral_smul,frechetTaylor_eq_ray] at line
  simp only [matrixTail,observedTail,matrixTaylor_eval]
  rw [← smul_smul]
  change (((d:ℝ):ℂ)^(k+1))⁻¹ * (g (z+(d:ℝ) • v) -
    ∑ i ∈ Finset.range (k+1),((d:ℝ):ℂ)^i*rayCoefficient g z v i) = _
  rw [line,add_sub_cancel_left]
  change _ = (k.factorial:ℝ)⁻¹ • ∫ t in (0:ℝ)..1, F (t,x)
  simp only [Complex.real_smul,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr d.property.ne'] <;> ring

/-- The full spatial jet cost of the width-divided matrix remainder.
Each derivative either acts on a diagonal argument or raises the raw
derivative order of q. -/
theorem matrixTail_spatial_jet (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀)
    (d b : Pos) (small : (d:ℝ)≤b) (J k beta : ℕ) (C : ℝ) (hc : 0≤C) (a : κ) (j : ν)
    (sq : ContDiff ℝ ∞ (fun y => q y a j))
    (raw : ∀ t ∈ Icc (0:ℝ) 1,∀ h≤J,(b:ℝ)^(beta+h)*
      ‖iteratedFDeriv ℝ (k+h) (fun y => q y a j)
        (z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x)‖≤C) :
    let l := (Real.sqrt (2*m))⁻¹
    SpatialObserverJet J x (fun y => (b:ℝ)^beta • matrixTail m q z y d k a j)
      (C*(max 1 |l|)^J*((2:ℝ)^J*(max 1 |l|)*(1+‖x‖))^k) := by
  intro l
  let g := fun y => q y a j
  let «D» := (2:ℝ)^J*(max 1 |l|)*(1+‖x‖)
  have hD : 0≤«D» := by dsimp [«D»]; positivity
  have ht : (0:ℝ)≤max 1 |l| := zero_le_one.trans (le_max_left ..)
  have hF : 0≤C*(max 1 |l|)^J := mul_nonneg hc (pow_nonneg ht _)
  cases k with
  | zero =>
    have p := affine_source_tensor_jet J 0 beta g sq z x d b small l 1 (by simp) C hc (raw 1 (by simp))
    let ev := (continuousMultilinearCurryFin0 ℝ X₀ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
    have one : ‖ev‖≤1 := (continuousMultilinearCurryFin0 ℝ X₀ ℂ).toLinearIsometry.norm_toContinuousLinearMap_le
    have h := atJet_linear ev one p
    apply ForcingJet.congr isOpen_univ (subset_univ _) (h.increase (by simp))
    intro y _
    simp [matrixTail_zero,ev,g,Function.comp_def,l]
  | succ k =>
    let F := fun p : ℝ × X₀ => (b:ℝ)^beta • spatialRayIntegrand k g z d l p
    have sf : ContDiff ℝ ∞ F := (spatialRayIntegrand_smooth k g sq z d l).const_smul _
    let C₁ := C*(max 1 |l|)^J*«D»^(k+1)
    have nonneg : 0≤C₁ := mul_nonneg hF (pow_nonneg hD _)
    have at_t (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        SpatialObserverJet J x (fun y => F (t,y)) C₁ := by
      have tp := affine_source_tensor_jet J (k+1) beta g sq z x d b small l t ht C hc (raw t ht)
      have vp := atJet_realScale l (atJet_identity J x)
      have diag := spatial_diagonal_jet J x (fun y => l • y) vp (k+1) _ tp
      have cap : (2:ℝ)^J*(|l| * (1+‖x‖))≤«D» := by
        dsimp only [«D»]
        rw [mul_assoc]
        gcongr
        exact le_max_right .. 
      have diag' := diag.increase (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap _) hF)
      have weight : |(1-t)^k|≤1 := by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
        exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])
      have p := (atJet_realScale ((1-t)^k) diag').increase (mul_le_of_le_one_left nonneg weight)
      apply ForcingJet.congr isOpen_univ (subset_univ _) p
      intro y _
      exact smul_comm ((b:ℝ)^beta) ((1-t)^k)
        ((iteratedFDeriv ℝ (k+1) g (z+(t*(d:ℝ)*l) • y))
          (fun _ : Fin (k+1) => l • y))
    have mean := segment_average_spatial_jet J x F sf C₁ nonneg at_t
    have fac : (1:ℝ)≤k.factorial := by exact_mod_cast Nat.factorial_pos k
    have one : |(k.factorial:ℝ)⁻¹|≤1 := by
      rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le fac))]
      exact inv_le_one_of_one_le₀ fac
    have fee := (atJet_realScale (k.factorial:ℝ)⁻¹ mean).increase (mul_le_of_le_one_left nonneg one)
    apply ForcingJet.congr isOpen_univ (subset_univ _) fee
    intro y _
    calc
      _ = (b:ℝ)^beta • ((k.factorial:ℝ)⁻¹ • ∫ t in (0:ℝ)..1, spatialRayIntegrand k g z d l (t,y)) :=
        congrArg (fun w : ℂ => (b:ℝ)^beta • w)
          (matrixTail_eq_spatial_integral m q z y d k a j (fun _ _ => sq.contDiffAt.of_le (by simp)))
      _ = _ := by
        change _ = (k.factorial:ℝ)⁻¹ • (∫ t in (0:ℝ)..1, (b:ℝ)^beta • spatialRayIntegrand k g z d l (t,y))
        rw [intervalIntegral.integral_smul,smul_comm]

private theorem atJet_mul {J : ℕ} {x : X₀} {f g : X₀ → ℂ} {C «D» : ℝ}
    (a : SpatialObserverJet J x f C) (b : SpatialObserverJet J x g «D») :
    SpatialObserverJet J x (fun y => f y*g y) ((2:ℝ)^J*C*«D») :=
  ForcingJet.bilinear isOpen_univ (subset_univ _) (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ..) a b

private theorem atJet_sum {I : Type*} [Fintype I] {J : ℕ} {x : X₀} (f : I → X₀ → ℂ) (C : ℝ)
    (cost : ∀ i,SpatialObserverJet J x (f i) C) :
    SpatialObserverJet J x (fun y => ∑ i,f i y) ((Fintype.card I : ℝ)*C) := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    ForcingJet.sum isOpen_univ (subset_univ _) Finset.univ f (fun _ => C) (fun i _ => cost i)

private theorem atJet_mulVec {J : ℕ} {x : X₀} (a : κ) (M : X₀ → Matrix κ ν ℂ) (v : X₀ → ν → ℂ)
    (b : ℝ) (beta j : ℕ) (C «D» : ℝ)
    (mat : ∀ t,SpatialObserverJet J x (fun y => b^beta • M y a t) C)
    (vec : ∀ t,SpatialObserverJet J x (fun y => b^j • v y t) «D») :
    SpatialObserverJet J x (fun y => b^(beta+j) • (M y *ᵥ v y) a)
      ((Fintype.card ν:ℝ)*((2:ℝ)^J*C*«D»)) := by
  have sum := atJet_sum (fun t y => (b^beta • M y a t)*(b^j • v y t)) _ (fun t => atJet_mul (mat t) (vec t))
  apply ForcingJet.congr isOpen_univ (subset_univ _) sum
  intro y _
  simp only [Matrix.mulVec,dotProduct,Complex.real_smul,Complex.ofReal_pow,pow_add,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by simp only [Complex.ofReal_mul,Complex.ofReal_pow] <;> ring

/-- The segment seminorm of one physical matrix. The free differential
order h is a spatial observation order, independent of the order k that
was already used by Taylor transport. -/
def RawSegmentSpatialJet (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (d b : ℝ)
    (J k beta : ℕ) (C : ℝ) : Prop :=
  ∀ a j,ContDiff ℝ ∞ (fun y => q y a j) ∧ ∀ t ∈ Icc (0:ℝ) 1,∀ h≤J,
    b^(beta+h)*‖iteratedFDeriv ℝ (k+h) (fun y => q y a j)
      (z+(t*d*(Real.sqrt (2*m))⁻¹) • x)‖ ≤ C

/-- Common growth in the spatial observer. All factors other than
the indicated polynomial growth are fixed by m and J. -/
def observerGrowth (m : ℝ) (J : ℕ) (x : X₀) :=
  (2:ℝ)^J*(max 1 |(Real.sqrt (2*m))⁻¹|)*(1+‖x‖)

private theorem observerGrowth_one (m : ℝ) (J : ℕ) (x : X₀) : 1≤observerGrowth m J x :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left ..))
    (by linarith [norm_nonneg x])

/-- Full spatial product jets for one tail of the signed, whitened stress
row. The extra d in the undifferentiated connection at s=0 is paid
using the same d/b on which the recursion is based. -/
theorem observedTail_spatial_jet (m : ℝ) (d b : Pos) (small : (d:ℝ)≤b)
    (H : Matrix (Fin n) (Fin n) ℂ) (z x : X₀) (car conn : X₀ → Matrix κ ν ℂ)
    (dir : Fin n → X₀ → Matrix κ ν ℂ) (regular : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (J S s j : ℕ) (hs : s≤S) (C F : ℝ) (hc : 0≤C) (hf : 0≤F) (f : Col (Fin n) ν)
    (principal : RawSegmentSpatialJet m (fun p => Complex.I • car p) z x d b J (s+1) s C)
    (dirs : ∀ i,RawSegmentSpatialJet m (dir i) z x d b J s s C)
    (gamma : RawSegmentSpatialJet m conn z x d b J (s-1) (max 1 s) C)
    (amp : ∀ t,SpatialObserverJet J x (fun y => (b:ℝ)^j • eval (fun i => (y i:ℂ)) (f t)) F)
    (env : ∀ i t,SpatialObserverJet J x (fun y => (b:ℝ)^j • eval (fun i => (y i:ℂ)) (envelopeRow m H i (f t))) F)
    (a : κ) :
    let P := stressOperators m H z car conn dir
    let tail := fun y => observedTail ((d:ℝ):ℂ) (fun f => observedStress m d H z y car conn dir f a)
      (fun k f => eval (fun i => (y i:ℂ)) (P k f a)) (s+1) f
    let U := C*(max 1 |(Real.sqrt (2*m))⁻¹|)^J*(observerGrowth m J x)^(S+1)
    SpatialObserverJet J x (fun y => (b:ℝ)^(s+j) • tail y)
      (((n:ℝ)+2)*((Fintype.card ν:ℝ)*((2:ℝ)^J*U*F))) := by
  intro P tail U
  let V := (Fintype.card ν:ℝ)*((2:ℝ)^J*U*F)
  have one := observerGrowth_one m J x
  have posU : 0≤U := by
    dsimp only [U]
    exact mul_nonneg (mul_nonneg hc (pow_nonneg (zero_le_one.trans (le_max_left ..)) _))
      (pow_nonneg (zero_le_one.trans one) _)
  have posV : 0≤V := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) posU) hf)
  let vals := fun y : X₀ => fun t => eval (fun i => (y i:ℂ)) (f t)
  let envs := fun i (y : X₀) t => eval (fun h => (y h:ℂ)) (envelopeRow m H i (f t))
  have entry (M : X₀ → Matrix κ ν ℂ) (r beta : ℕ) (hr : r≤S+1)
      (raw : RawSegmentSpatialJet m M z x d b J r beta C) (v : X₀ → ν → ℂ)
      (fee : ∀ t,SpatialObserverJet J x (fun y => (b:ℝ)^j • v y t) F) :
      SpatialObserverJet J x (fun y => (b:ℝ)^(beta+j) • (matrixTail m M z y d r *ᵥ v y) a) V := by
    apply atJet_mulVec a _ v b beta j U F _ fee
    intro t
    have cap := matrixTail_spatial_jet m M z x d b small J r beta C hc a t (raw a t).1 (raw a t).2
    exact cap.increase (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one hr)
      (mul_nonneg hc (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)))
  let A := fun r (y : X₀) => (matrixTail m (fun p => Complex.I • car p) z y d r *ᵥ vals y) a
  let «D» := fun r (y : X₀) => ∑ i,(matrixTail m (dir i) z y d r *ᵥ envs i y) a
  let G := fun r (y : X₀) => (matrixTail m conn z y d r *ᵥ vals y) a
  have pa : SpatialObserverJet J x (fun y => (b:ℝ)^(s+j) • A (s+1) y) V :=
    entry _ _ _ (by omega) principal vals amp
  have pd : SpatialObserverJet J x (fun y => (b:ℝ)^(s+j) • «D» s y) ((n:ℝ)*V) := by
    have sum := atJet_sum (fun i y => (b:ℝ)^(s+j) • (matrixTail m (dir i) z y d s *ᵥ envs i y) a) V
      (fun i => entry (dir i) _ _ (by omega) (dirs i) (envs i) (env i))
    simpa only [«D»,Finset.smul_sum,Fintype.card_fin] using sum
  have pg : SpatialObserverJet J x (fun y => (b:ℝ)^(max 1 s+j) • G (s-1) y) V :=
    entry conn _ _ (by omega) gamma vals amp
  let g := fun y => if s=0 then ((d:ℝ):ℂ)*G 0 y else G (s-1) y
  have paidG : SpatialObserverJet J x (fun y => (b:ℝ)^(s+j) • g y) V := by
    by_cases h : s=0
    · subst s
      have ratio : |(d:ℝ)/(b:ℝ)|≤1 := by
        rw [abs_of_pos (div_pos d.property b.property)]
        exact (div_le_one b.property).2 small
      have paid := (atJet_realScale ((d:ℝ)/(b:ℝ)) pg).increase (mul_le_of_le_one_left posV ratio)
      apply ForcingJet.congr isOpen_univ (subset_univ _) paid
      intro y _
      simp only [g,if_pos rfl,Nat.zero_add,Nat.zero_sub,max_eq_left (Nat.zero_le 1),pow_add,pow_one,
        Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.mpr b.property.ne'] <;> ring <;> simp
    · simpa only [g,if_neg h,max_eq_right (Nat.one_le_iff_ne_zero.mpr h)] using pg
  have sum := ForcingJet.add isOpen_univ (subset_univ _)
    (ForcingJet.add isOpen_univ (subset_univ _) pa pd) paidG
  apply ForcingJet.congr isOpen_univ (subset_univ _) (sum.increase (le_of_eq (by change V+n*V+V=(n+2)*V; ring)))
  intro y _
  have eq := observedTail_three_matrices m d H z y car conn dir regular a f (s+1)
  change (b:ℝ)^(s+j) • tail y = _
  dsimp only [tail]
  rw [eq]
  cases s <;> simp [shiftedRemainder,g,A,«D»,G,vals,envs,smul_add]

private theorem spatial_const (J : ℕ) (x : X₀) (c : ℂ) :
    SpatialObserverJet J x (fun _ => c) ‖c‖ := by
  apply (atJet_iff ..).2
  refine ⟨contDiff_const,norm_nonneg _,?_⟩
  intro k _
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) _,Pi.zero_apply,norm_zero]; positivity

private theorem spatial_coordinate (J : ℕ) (x : X₀) (i : Fin n) :
    SpatialObserverJet J x (fun y => (y i:ℂ)) (1+‖x‖) := by
  let L : X₀ →L[ℝ] ℂ := Complex.ofRealCLM ∘L PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have one : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(y i:ℂ)‖ ≤ 1 * ‖y‖
    rw [Complex.norm_real, one_mul]
    exact PiLp.norm_apply_le y i
  exact atJet_linear L one (atJet_identity J x)

/-- Every spatial derivative of a polynomial is estimated using the original
bounded coefficient box. Compact pricing can therefore precede the choice
of both the sample and the spatial observation point. -/
theorem polynomial_box_spatial_jet (J «D» : ℕ) (x : X₀) (f : Pol (Fin n)) (degree : f.totalDegree≤«D»)
    (fee : ℝ) (hc : 0≤fee)
    (coeff : ∀ v : Fin n → Fin («D»+1),‖f.coeff (boundedMomentExponent «D» v)‖≤fee) :
    SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) f)
      ((Fintype.card (Fin n → Fin («D»+1)):ℝ)*(2:ℝ)^(J*(n+1+«D»))*fee*(1+‖x‖)^«D») := by
  classical
  let A := (2:ℝ)^J
  let W := 1+‖x‖
  let B := A*W
  have aone : 1≤A := one_le_pow₀ (by norm_num)
  have wone : 1≤W := by dsimp [W]; linarith [norm_nonneg x]
  have bone : 1≤B := one_le_mul_of_one_le_of_one_le aone wone
  have monomial (i : Fin n) (k : ℕ) : SpatialObserverJet J x (fun y => (y i:ℂ)^k) (B^k) := by
    induction k with
    | zero => simpa only [pow_zero,norm_one] using spatial_const J x 1
    | succ k ih =>
      have h := atJet_mul ih (spatial_coordinate J x i)
      simpa only [pow_succ] using h.increase (le_of_eq (by change A*B^k*W=B^k*B; dsimp only [B]; ring))
  have prod (e : Fin n →₀ ℕ) (s : Finset (Fin n)) :
      SpatialObserverJet J x (fun y => ∏ i ∈ s,(y i:ℂ)^e i) (A^s.card*B^(∑ i ∈ s,e i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,Finset.card_empty,pow_zero,Finset.sum_empty,mul_one,norm_one]
        using spatial_const J x 1
    | insert i s off ih =>
      simp only [Finset.prod_insert off,Finset.card_insert_of_notMem off,Finset.sum_insert off]
      have p := atJet_mul (monomial i (e i)) ih
      exact p.increase (le_of_eq (by change A*B^(e i)*(A^s.card*B^_) = _; rw [pow_succ,pow_add]; ring))
  let box := (Finset.univ : Finset (Fin n → Fin («D»+1))).image (boundedMomentExponent «D»)
  have toBox (e : Fin n →₀ ℕ) (he : e∈f.support) : ∃ v : Fin n → Fin («D»+1),boundedMomentExponent «D» v=e := by
    let v (i : Fin n) : Fin («D»+1) := ⟨e i,Nat.lt_succ_of_le ((monomial_le_degreeOf i he).trans
      ((degreeOf_le_totalDegree f i).trans degree))⟩
    exact ⟨v,Finsupp.ext fun i => boundedMomentExponent_apply «D» v i⟩
  have size : f.support.card≤Fintype.card (Fin n → Fin («D»+1)) := by
    apply (Finset.card_le_card (show f.support⊆box from ?_)).trans
    · exact Finset.card_image_le.trans_eq Finset.card_univ
    · intro e he
      obtain ⟨v,eq⟩ := toBox e he
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,eq⟩
  let U := A*fee*(A^n*B^«D»)
  have pu : 0≤U := mul_nonneg (mul_nonneg (zero_le_one.trans aone) hc)
    (mul_nonneg (pow_nonneg (zero_le_one.trans aone) _) (pow_nonneg (zero_le_one.trans bone) _))
  have each (e : Fin n →₀ ℕ) (he : e∈f.support) :
      SpatialObserverJet J x (fun y => f.coeff e*∏ i,(y i:ℂ)^e i) U := by
    obtain ⟨v,eq⟩ := toBox e he
    have hc' := eq ▸ coeff v
    have deg : (∑ i,e i)≤«D» := by
      have h := (le_totalDegree he).trans degree
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    have mul := atJet_mul (spatial_const J x (f.coeff e)) (prod e Finset.univ)
    apply mul.increase
    simp only [Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc' (zero_le_one.trans aone))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bone deg) (pow_nonneg (zero_le_one.trans aone) _))
      (mul_nonneg (pow_nonneg (zero_le_one.trans aone) _) (pow_nonneg (zero_le_one.trans bone) _))
      (mul_nonneg (zero_le_one.trans aone) hc)
  have h := ForcingJet.sum isOpen_univ (subset_univ _) f.support
    (fun e (y : X₀) => f.coeff e*∏ i,(y i:ℂ)^e i) (fun _ => U) each
  have price : (∑ _e ∈ f.support,U) ≤
      (Fintype.card (Fin n → Fin («D»+1)):ℝ)*(2:ℝ)^(J*(n+1+«D»))*fee*(1+‖x‖)^«D» := by
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      (f.support.card:ℝ)*U ≤ (Fintype.card (Fin n → Fin («D»+1)):ℝ)*U :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) pu
      _ = _ := by
        dsimp only [U,B,W,A]
        simp only [Nat.mul_add,Nat.mul_one,pow_add,pow_mul,mul_pow] <;> ring
  apply ForcingJet.congr isOpen_univ (subset_univ _) (h.increase price)
  intro y _
  exact eval_eq' _ _

/-- The list consists of the actual material polynomials. A single compact
coefficient price buys the spatial jet of each scaled covector and its
full horizontal or chirp envelope at all observers. -/
theorem compact_column_spatial_jet {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set Z) (compact : IsCompact K) (data : List (Z → Col (Fin n) ν))
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (m : ℝ) (J «D» : ℕ)
    (smooth : ∀ f ∈ data,SmoothColumnOn K f)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) :
    ∃ M : ℝ,0≤M ∧ ∀ f ∈ data,∀ z ∈ K,RowDegree «D» (f z) → ∀ x : X₀,∀ j,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (f z j)) (M*(1+‖x‖)^(«D»+1)) ∧
      ∀ i,SpatialObserverJet J x (fun y => eval (fun t => (y t:ℂ)) (envelopeRow m (H z) i (f z j)))
        (M*(1+‖x‖)^(«D»+1)) := by
  classical
  let row (f : Z → Col (Fin n) ν) (a : Option (Fin n)) (j : ν) (z : Z) := match a with
    | none => f z j
    | some i => envelopeRow m (H z) i (f z j)
  have reg (f : Z → Col (Fin n) ν) (hf : f∈data) (a : Option (Fin n)) (j : ν) :
      SmoothCoefficientsOn K (row f a j) := by
    cases a with
    | none => exact smooth f hf j
    | some i =>
      have l : SmoothCoefficientsOn K (fun z => linearPhaseRow (H z i)) := by
        apply SmoothCoefficientsOn.sum
        intro t _
        simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hH i t) (SmoothCoefficientsOn.const (X t : Pol (Fin n)))
      have p := smooth f hf j
      exact ((SmoothCoefficientsOn.const (C (Real.sqrt (2*m):ℂ))).mul (p.partialDerivative i)).add
        (((SmoothCoefficientsOn.const (C (Complex.I*(Real.sqrt (2*m):ℂ)⁻¹))).mul l).mul p)
  let I := Fin data.length × Option (Fin n) × ν × (Fin n → Fin («D»+2))
  let cost (i : I) (z : Z) := ‖(row data[i.1] i.2.1 i.2.2.1 z).coeff (boundedMomentExponent («D»+1) i.2.2.2)‖
  have fee (i : I) : ∃ M : ℝ,∀ z ∈ K,cost i z≤M := by
    obtain ⟨M,hm⟩ := compact.bddAbove_image ((reg data[i.1] (List.getElem_mem ..) _ _ _).continuousOn.norm)
    exact ⟨M,fun z hz => hm ⟨z,hz,rfl⟩⟩
  choose M bound using fee
  let A := ∑ i : I,max 0 (M i)
  have ha : 0≤A := Finset.sum_nonneg fun _ _ => le_max_left .. 
  have each (i : I) (z : Z) (hz : z∈K) : cost i z≤A := (bound i z hz).trans
    ((le_max_right ..).trans (Finset.single_le_sum (f:=fun j => max 0 (M j))
      (fun _ _ => le_max_left ..) (Finset.mem_univ i)))
  refine ⟨(Fintype.card (Fin n → Fin («D»+2)):ℝ)*(2:ℝ)^(J*(n+1+(«D»+1)))*A,by positivity,?_⟩
  intro f hf z hz grade x j
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hf
  let p : Fin data.length := ⟨i,hi⟩
  have cap (a : Option (Fin n)) (hd : (row f a j z).totalDegree≤«D»+1) :=
    polynomial_box_spatial_jet J («D»+1) x (row f a j z) hd A ha (fun v => by
      have hget : data[p] = f := e
      rw [← hget]
      exact each (p,a,j,v) z hz)
  exact ⟨cap none ((grade j).trans (Nat.le_succ _)),fun i => cap (some i) (envelopeRow_degree m (H z) i (grade j))⟩

/-- Assemble every Cauchy diagonal on its own b power before returning
to the physical observer. The estimate retains the entire gain w(d/b)^S
and the actual additional factor d from the first surviving row. -/
theorem finite_stress_spatial_jet (J S : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z x : X₀)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : Fin n → X₀ → Matrix κ ν ℂ)
    (reg : ∀ a j,DifferentiableAt ℝ (fun y => car y a j) z)
    (d b : Pos) (small : (d:ℝ)≤b) (w : {r:ℝ // 0≤r}) (C F : ℝ) (hc : 0≤C) (hf : 0≤F)
    (vs : List (Col (Fin n) ν)) (len : vs.length=S+1)
    (cancel : CoefficientsVanish (stressOperators m H z car conn dir) vs)
    (ca : ∀ s≤S,RawSegmentSpatialJet m (fun p => Complex.I • car p) z x d b J (s+1) s C)
    (di : ∀ s≤S,∀ i,RawSegmentSpatialJet m (dir i) z x d b J s s C)
    (ga : ∀ s≤S,RawSegmentSpatialJet m conn z x d b J (s-1) (max 1 s) C)
    (amp : ∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs,∀ j,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (f j)) F ∧
      ∀ i,SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m H i (f j))) F) (a : κ) :
    let U := C*(max 1 |(Real.sqrt (2*m))⁻¹|)^J*(observerGrowth m J x)^(S+1)
    let «D» := ((n:ℝ)+2)*((Fintype.card ν:ℝ)*((2:ℝ)^J*U*F))
    SpatialObserverJet J x
      (fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) (fun f => observedStress m d H z y car conn dir f a) vs)
      (((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*«D»)) := by
  intro U «D»
  let P := stressOperators m H z car conn dir
  let tails := fun (y : X₀) => observedTail ((d:ℝ):ℂ) (fun f => observedStress m d H z y car conn dir f a)
    (fun k f => eval (fun i => (y i:ℂ)) (P k f a))
  have bound (xs : List (Col (Fin n) ν)) (s : ℕ) (hl : s+xs.length=S+1)
      (amplitude : ∀ f ∈ normalizeHistory ((b:ℝ):ℂ) xs,∀ j,
        SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (f j)) F ∧
        ∀ i,SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m H i (f j))) F) :
      SpatialObserverJet J x (fun y => (b:ℝ)^S • tailValue (tails y) (s+1) xs) (xs.length*«D») := by
    induction xs generalizing s with
    | nil =>
      simpa only [tailValue,smul_zero,List.length_nil,Nat.cast_zero,zero_mul,norm_zero] using spatial_const J x 0
    | cons f rest ih =>
      have index : s+rest.length=S := by simp only [List.length_cons] at hl; omega
      have hs : s≤S := by omega
      let r : ℂ := ((b:ℝ):ℂ)^rest.length
      have p := amplitude (r • f) (List.mem_cons_self ..)
      have ap (j : ν) : SpatialObserverJet J x (fun y => (b:ℝ)^rest.length • eval (fun i => (y i:ℂ)) (f j)) F := by
        apply ForcingJet.congr isOpen_univ (subset_univ _) ((p j).1)
        intro y _
        simp only [Pi.smul_apply,smul_eq_C_mul,map_mul,eval_C,r,Complex.real_smul,Complex.ofReal_pow]
      have ep (i : Fin n) (j : ν) : SpatialObserverJet J x
          (fun y => (b:ℝ)^rest.length • eval (fun t => (y t:ℂ)) (envelopeRow m H i (f j))) F := by
        apply ForcingJet.congr isOpen_univ (subset_univ _) ((p j).2 i)
        intro y _
        simp only [Pi.smul_apply,envelopeRow_scale]
        simp only [smul_eq_C_mul,map_mul,eval_C,r,Complex.real_smul,Complex.ofReal_pow]
      have h := observedTail_spatial_jet m d b small H z x car conn dir reg J S s rest.length hs C F hc hf f
        (ca s hs) (di s hs) (ga s hs) ap ep a
      change SpatialObserverJet J x (fun y => (b:ℝ)^(s+rest.length) • tails y (s+1) f) «D» at h
      rw [index] at h
      have tail := ih (s+1) (by omega) (fun p hp => amplitude p (List.mem_cons_of_mem _ hp))
      have sum := ForcingJet.add isOpen_univ (subset_univ _) h tail
      apply ForcingJet.congr isOpen_univ (subset_univ _) (sum.increase (le_of_eq (by simp [Nat.cast_add]; ring)))
      intro y _
      simp only [tailValue,smul_add,Pi.add_apply]
  let scalar := ((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*(d:ℝ)
  have ps : 0≤scalar := mul_nonneg (mul_nonneg w.property (pow_nonneg (div_nonneg d.property.le b.property.le) _)) d.property.le
  have h := atJet_realScale scalar (bound vs 0 (by omega) amp)
  apply ForcingJet.congr isOpen_univ (subset_univ _) (h.increase (le_of_eq (by
    rw [abs_of_nonneg ps,len,Nat.cast_add,Nat.cast_one]; dsimp only [scalar]; ring)))
  intro y _
  change ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) (fun f => observedStress m d H z y car conn dir f a) vs =
    scalar • ((b:ℝ)^S • tailValue (tails y) 1 vs)
  rw [observedStress_factor S m d.property b.property w H z y car conn dir vs len cancel a]
  simp only [scalar,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  change _ = _ * (_ * tailValue (tails y) 1 vs)
  ring

/-- In physical coordinates the spatial evaluation uses the real derivative
of the affine observer. The exact derivative dilation is v*‖L‖ and may be
larger than one. -/
theorem spatial_jet_in_physical_coordinates {J : ℕ} (z u : X₀) (L : X₀ →L[ℝ] X₀)
    (v : Pos) (f : X₀ → ℂ) (C : ℝ) (fee : SpatialObserverJet J (z+L u) f C) :
    ∀ k≤J,(v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => f (z+L y)) u‖≤(max 1 ((v:ℝ)*‖L‖))^J*C := by
  obtain ⟨sf,hc,p⟩ := (atJet_iff ..).1 fee
  intro k hk
  rw [material_affine_slice_jet f sf z L u k]
  have op := (iteratedFDeriv ℝ k f (z+L u)).norm_compContinuousLinearMap_le (fun _ : Fin k => L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at op
  calc
    _ ≤ (v:ℝ)^k*(‖iteratedFDeriv ℝ k f (z+L u)‖*‖L‖^k) :=
      mul_le_mul_of_nonneg_left op (pow_nonneg v.property.le _)
    _ = ((v:ℝ)*‖L‖)^k*‖iteratedFDeriv ℝ k f (z+L u)‖ := by ring
    _ ≤ (max 1 ((v:ℝ)*‖L‖))^J*C := mul_le_mul
      ((pow_le_pow_left₀ (mul_nonneg v.property.le (norm_nonneg _)) (le_max_right ..) _).trans
        (pow_le_pow_right₀ (le_max_left ..) hk)) (p k hk) (norm_nonneg _)
      (pow_nonneg (zero_le_one.trans (le_max_left ..)) _)

private theorem spatial_raw_switch (m : ℝ) (z x : X₀) (d b : Pos) (J k beta : ℕ) (C : ℝ)
    (A B : X₀ → Matrix κ ν ℂ) (sB : ∀ a j,ContDiff ℝ ∞ (fun y => B y a j))
    (same : ∀ t ∈ Icc (0:ℝ) 1,B =ᶠ[𝓝 (z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x)] A)
    (raw : ∀ a j,∀ t ∈ Icc (0:ℝ) 1,∀ h≤J,(b:ℝ)^(beta+h)*
      ‖iteratedFDeriv ℝ (k+h) (fun y => A y a j) (z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x)‖≤C) :
    RawSegmentSpatialJet m B z x d b J k beta C := by
  intro a j
  refine ⟨sB a j,?_⟩
  intro t ht h hh
  have eq : (fun y => B y a j) =ᶠ[𝓝 (z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x)] (fun y => A y a j) :=
    (same t ht).fun_comp (fun M => M a j)
  rw [(eq.iteratedFDeriv ℝ (k+h)).eq_of_nhds]
  exact raw a j t ht h hh

private theorem matrixTaylor_germ (m : ℝ) (z : X₀) (k : ℕ)
    (A B : X₀ → Matrix κ ν ℂ) (eq : A =ᶠ[𝓝 z] B) :
    matrixTaylor m A z k = matrixTaylor m B z k := by
  funext a j
  have h := ((eq.fun_comp (fun M => M a j)).iteratedFDeriv ℝ k).eq_of_nhds
  change iteratedFDeriv ℝ k (fun y => A y a j) z=iteratedFDeriv ℝ k (fun y => B y a j) z at h
  simp only [matrixTaylor,entryTaylor,h]

private theorem stressOperators_germ (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z : X₀)
    (C C' G G' : X₀ → Matrix κ ν ℂ) («D» D' : Fin n → X₀ → Matrix κ ν ℂ)
    (c : C =ᶠ[𝓝 z] C') (g : G =ᶠ[𝓝 z] G') (ds : ∀ i,«D» i =ᶠ[𝓝 z] D' i) :
    stressOperators m H z C G «D» = stressOperators m H z C' G' D' := by
  have bc := c.eq_of_nhds
  have bd : (fun i => «D» i z) = fun i => D' i z := funext fun i => (ds i).eq_of_nhds
  have df : (fun i a j => fderiv ℝ (fun y => C y a j) z (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      fun i a j => fderiv ℝ (fun y => C' y a j) z (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    funext i a j
    rw [show fderiv ℝ (fun y => C y a j) z=fderiv ℝ (fun y => C' y a j) z from
      (c.fun_comp (fun M => M a j)).fderiv_eq]
  have car (k : ℕ) : matrixTaylor m (fun y => Complex.I • C y) z k =
      matrixTaylor m (fun y => Complex.I • C' y) z k :=
    matrixTaylor_germ m z k _ _ (c.fun_comp (fun M => Complex.I • M))
  have dir := fun k i => matrixTaylor_germ m z k _ _ (ds i)
  have gamma := fun k => matrixTaylor_germ m z k _ _ g
  funext k
  match k with
  | 0 => simp only [stressOperators,bc]
  | 1 => simp only [stressOperators,df,bd]
  | k+2 =>
    funext f
    simp only [stressOperators,higherStress,car,dir,gamma,Function.comp_def]

/-- A single compactly supported continuation works for all source matrices
and for every numerical derivative order, while retaining the original germ
on an open neighborhood of the complete observer segment. -/
theorem exists_segment_matrix_extension (m : ℝ) (z x : X₀) (d : Pos) (O : Set X₀) (op : IsOpen O)
    (inside : ∀ t ∈ Icc (0:ℝ) 1,z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x ∈ O) :
    ∃ (θ : X₀ → ℝ) (V : Set X₀),IsOpen V ∧ (∀ t ∈ Icc (0:ℝ) 1,
      z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x ∈ V) ∧ EqOn θ (fun _ => 1) V ∧
      ∀ q : X₀ → ℂ,ContDiffOn ℝ ∞ q O → ContDiff ℝ ∞ (fun y => θ y • q y) := by
  let ray := fun t : ℝ => z+(t*(d:ℝ)*(Real.sqrt (2*m))⁻¹) • x
  have smooth : Continuous ray :=
    continuous_const.add (((continuous_id.mul continuous_const).mul continuous_const).smul continuous_const)
  have sub : ray '' Icc 0 1 ⊆ O := by rintro _ ⟨t,ht,rfl⟩; exact inside t ht
  obtain ⟨θ,V,regular,_,supported,_,openV,track,one⟩ := Smoothing.exists_buffer_cutoff
    (isCompact_Icc.image smooth) op sub
  refine ⟨θ,V,openV,fun t ht => track ⟨t,ht,rfl⟩,one,?_⟩
  intro q sq
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases active : y ∈ tsupport θ
  · exact regular.contDiffAt.smul (sq.contDiffAt (op.mem_nhds (supported active)))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp active] with u hu
    simp only [show θ u=0 from hu,zero_smul,Pi.zero_apply]

/-- Original local matrices, prior to multiplication by a compact extension.
Only their fixed open buffer and true b-weighted spatial derivatives along
the segment are used; no Taylor remainder or projected stress is supplied. -/
def SegmentRawRows (m : ℝ) (q : X₀ → Matrix κ ν ℂ) (z x : X₀) (d b : ℝ)
    (J k beta : ℕ) (C : ℝ) : Prop :=
  ∀ a j,∀ t ∈ Icc (0:ℝ) 1,∀ h≤J,b^(beta+h)*‖iteratedFDeriv ℝ (k+h) (fun y => q y a j)
    (z+(t*d*(Real.sqrt (2*m))⁻¹) • x)‖≤C

/-- The actual physical coordinate jet on a local stress chart, with its
chosen observation width v and affine coordinate L. The source list is the
same one whose Cauchy diagonals vanish at z. The compact extension is
constructed in the proof and disappears from the physical output. -/
theorem local_wave_physical_jet (J S : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (z u q₀ : X₀)
    (L : X₀ →L[ℝ] X₀) (v d b : Pos) (small : (d:ℝ)≤b) (w : {r:ℝ // 0≤r})
    (O : Set X₀) (op : IsOpen O) (car conn : X₀ → Matrix κ ν ℂ) (dir : Fin n → X₀ → Matrix κ ν ℂ)
    (sc : ∀ a j,ContDiffOn ℝ ∞ (fun y => car y a j) O) (sg : ∀ a j,ContDiffOn ℝ ∞ (fun y => conn y a j) O)
    (sd : ∀ i a j,ContDiffOn ℝ ∞ (fun y => dir i y a j) O)
    (C F : ℝ) (hc : 0≤C) (hf : 0≤F) (vs : List (Col (Fin n) ν)) (len : vs.length=S+1)
    (cancel : CoefficientsVanish (stressOperators m H z car conn dir) vs) :
    let x := q₀+L u
    let l := (Real.sqrt (2*m))⁻¹
    let U := C*(max 1 |l|)^J*(observerGrowth m J x)^(S+1)
    let «D» := ((n:ℝ)+2)*((Fintype.card ν:ℝ)*((2:ℝ)^J*U*F))
    (∀ t ∈ Icc (0:ℝ) 1,z+(t*(d:ℝ)*l) • x∈O) →
    (∀ s≤S,SegmentRawRows m (fun p => Complex.I • car p) z x d b J (s+1) s C) →
    (∀ s≤S,∀ i,SegmentRawRows m (dir i) z x d b J s s C) →
    (∀ s≤S,SegmentRawRows m conn z x d b J (s-1) (max 1 s) C) →
    (∀ f ∈ normalizeHistory ((b:ℝ):ℂ) vs,∀ j,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (f j)) F ∧
      ∀ i,SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m H i (f j))) F) →
    ∀ a k,k≤J → (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ)
      (fun f => observedStress m d H z (q₀+L y) car conn dir f a) vs) u‖ ≤
      (max 1 ((v:ℝ)*‖L‖))^J*(((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*«D»)) := by
  intro x l U «D» track ca di ga amplitude
  obtain ⟨θ,V,opV,spine,one,cut⟩ := exists_segment_matrix_extension m z x d O op track
  let cutM := fun (M : X₀ → Matrix κ ν ℂ) (y : X₀) => θ y • M y
  have germ (M : X₀ → Matrix κ ν ℂ) {p : X₀} (hp : p∈V) : cutM M =ᶠ[𝓝 p] M := by
    filter_upwards [opV.mem_nhds hp] with y hy
    simp only [cutM,one hy,one_smul]
  have head : z∈V := by simpa only [zero_mul,zero_smul,add_zero] using spine 0 (by simp)
  have cs := stressOperators_germ m H z (cutM car) car (cutM conn) conn (fun i => cutM (dir i)) dir
    (germ _ head) (germ _ head) (fun i => germ _ head)
  have sCar (a j) : ContDiff ℝ ∞ (fun y => cutM car y a j) := cut _ (sc a j)
  have sConn (a j) : ContDiff ℝ ∞ (fun y => cutM conn y a j) := cut _ (sg a j)
  have sDir (i a j) : ContDiff ℝ ∞ (fun y => cutM (dir i) y a j) := cut _ (sd i a j)
  have pa (s) (hs : s≤S) := spatial_raw_switch m z x d b J (s+1) s C
    (fun p => Complex.I • car p) (fun p => Complex.I • cutM car p)
    (fun a j => (sCar a j).const_smul Complex.I)
    (fun t ht => (germ _ (spine t ht)).fun_comp (fun M => Complex.I • M)) (ca s hs)
  have pd (s) (hs : s≤S) (i) := spatial_raw_switch m z x d b J s s C (dir i) (cutM (dir i))
    (sDir i) (fun t ht => germ _ (spine t ht)) (di s hs i)
  have pg (s) (hs : s≤S) := spatial_raw_switch m z x d b J (s-1) (max 1 s) C conn (cutM conn)
    sConn (fun t ht => germ _ (spine t ht)) (ga s hs)
  intro a k hk
  have h := finite_stress_spatial_jet J S m H z x (cutM car) (cutM conn) (fun i => cutM (dir i))
    (fun a j => (sCar a j).differentiable (by simp) z) d b small w C F hc hf vs len (by rw [cs]; exact cancel) pa pd pg amplitude a
  have physical := spatial_jet_in_physical_coordinates q₀ u L v _ _ h k hk
  have atx : z+((d:ℝ)*l) • x ∈ V := by simpa only [one_mul] using spine 1 (by simp)
  have t : Tendsto (fun y : X₀ => z+((d:ℝ)*l) • (q₀+L y)) (𝓝 u) (𝓝 (z+((d:ℝ)*l) • x)) :=
    (show Continuous (fun y : X₀ => z+((d:ℝ)*l) • (q₀+L y)) from
      continuous_const.add ((continuous_const.add L.continuous).const_smul ((d:ℝ)*l))).continuousAt
  have same : (fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) (fun f => observedStress m d H z (q₀+L y) car conn dir f a) vs) =ᶠ[𝓝 u]
      (fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ) (fun f => observedStress m d H z (q₀+L y)
        (cutM car) (cutM conn) (fun i => cutM (dir i)) f a) vs) := by
    filter_upwards [t (opV.mem_nhds atx)] with y hy
    have eq : θ (z+((d:ℝ)*l) • (q₀+L y))=1 := one hy
    simp only [observedStress,cutM,l] at eq ⊢
    simp only [eq,one_smul]
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  exact physical

/-- Price the actual recursively constructed columns, including the spatial
jets of every chirped envelope, over the original compact material menu.
All constants here precede physical widths, observation sites and weights. -/
theorem exists_compact_transport_spatial_jet {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Set Z) (compact : IsCompact K) (J S : ℕ)
    (Q : Z → ℕ → Col (Fin n) ν → Col (Fin n) κ) (R : Z → Matrix ν κ ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (m : ℝ) (hm : 0<m)
    (U : Z → Matrix (Fin n) (Fin 2) ℂ) (b : Z → ℂ) (H : Z → Matrix (Fin n) (Fin n) ℂ)
    (hQ : ∀ k,0<k → k≤S+1 → ∀ f,SmoothColumnOn K f → SmoothColumnOn K (fun z => Q z k (f z)))
    (hR : ∀ i a,ContDiffOn ℝ ∞ (fun z => R z i a) K) (hL : ∀ a i,ContDiffOn ℝ ∞ (fun z => L z a i) K)
    (hB : ∀ i,ContDiffOn ℝ ∞ (fun z => B z i) K) (hU : ∀ i a,ContDiffOn ℝ ∞ (fun z => U z i a) K)
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z => H z i j) K) (hb : ContDiffOn ℝ ∞ b K)
    (pos : ∀ z ∈ K,(twoColumnGram (U z)).PosDef)
    (reserve : ∀ z ∈ K,∀ i ≤ 3*S+Fintype.card (Fin n),∀ j ≤ 3*S+Fintype.card (Fin n),
      ((i:ℝ)+1)*spectralPlus (gramCross (U z)) (gramDet (U z))+
        ((j:ℝ)+1)*spectralMinus (gramCross (U z)) (gramDet (U z)) ≠ 0) :
    ∃ C : ℝ,0≤C ∧ ∀ z ∈ K,∀ p ∈ normalizedCoefficients (Q z) (R z) (L z) (B z) m (U z) (b z) S,
      RowDegree (3*S) p → ∀ x : X₀,∀ j,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (p j)) (C*(1+‖x‖)^(3*S+1)) ∧ ∀ i,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m (H z) i (p j)))
        (C*(1+‖x‖)^(3*S+1)) := by
  let menus := materialCoefficients Q R L B m U b S
  have smooth := materialCoefficients_smooth S Q R L B m hm U b hQ hR hL hB hU hb pos reserve S le_rfl
  obtain ⟨C,hc,fee⟩ := compact_column_spatial_jet K compact menus H m J (3*S) smooth hH
  refine ⟨C,hc,?_⟩
  intro z hz p mem grade x j
  rw [← materialCoefficients_eval Q R L B m U b S z] at mem
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
  exact fee g hg z hz grade x j

/-- Apply the compact amplitude purchase to the original list C₀,…,C_S.
All spatial observations concern the same uncut, demodulated row at the
physical observer and use the same signed symbol cancellation. -/
theorem prepaid_chirped_spatial_stress (J S : ℕ) (m : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (z u q₀ : X₀) (A : X₀ →L[ℝ] X₀) (v d b : Pos) (small : (d:ℝ)≤b)
    (w : {r:ℝ // 0≤r}) (O : Set X₀) (op : IsOpen O)
    (car conn : X₀ → Matrix κ ν ℂ) (dir : Fin n → X₀ → Matrix κ ν ℂ)
    (sc : ∀ a j,ContDiffOn ℝ ∞ (fun y => car y a j) O) (sg : ∀ a j,ContDiffOn ℝ ∞ (fun y => conn y a j) O)
    (sd : ∀ i a j,ContDiffOn ℝ ∞ (fun y => dir i y a j) O)
    (Q : ℕ → Col (Fin n) ν → Col (Fin n) κ) (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ)
    (B : ν → ℂ) (U : Matrix (Fin n) (Fin 2) ℂ) (C₀ C : ℝ) (hc : 0≤C₀) (hc' : 0≤C) :
    let P := stressOperators m H z car conn dir
    let M := Complex.I • car z
    let vs := transportCoefficients P M L B m U S R
    let x := q₀+A u
    let l := (Real.sqrt (2*m))⁻¹
    let F := C*(1+‖x‖)^(3*S+1)
    let V := C₀*(max 1 |l|)^J*(observerGrowth m J x)^(S+1)
    let fee := ((n:ℝ)+2)*((Fintype.card ν:ℝ)*((2:ℝ)^J*V*F))
    (∀ k,0<k → k≤S+1 → Q k=normalizedOperator ((b:ℝ):ℂ) P k) →
    (∀ f ∈ normalizedCoefficients Q R L B m U ((b:ℝ):ℂ) S,RowDegree (3*S) f → ∀ j,
      SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (f j)) F ∧
      ∀ i,SpatialObserverJet J x (fun y => eval (fun i => (y i:ℂ)) (envelopeRow m H i (f j))) F) →
    GradedCoefficients vs → CoefficientsVanish P vs →
    (∀ t ∈ Icc (0:ℝ) 1,z+(t*(d:ℝ)*l) • x∈O) →
    (∀ s≤S,SegmentRawRows m (fun p => Complex.I • car p) z x d b J (s+1) s C₀) →
    (∀ s≤S,∀ i,SegmentRawRows m (dir i) z x d b J s s C₀) →
    (∀ s≤S,SegmentRawRows m conn z x d b J (s-1) (max 1 s) C₀) →
    ∀ a k,k≤J → (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun y => ((w:ℝ):ℂ)*waveValue ((d:ℝ):ℂ)
      (fun f => observedStress m d H z (q₀+A y) car conn dir f a) vs) u‖ ≤
      (max 1 ((v:ℝ)*‖A‖))^J*(((w:ℝ)*((d:ℝ)/(b:ℝ))^S)*((d:ℝ)*(S+1)*fee)) := by
  intro P M vs x l F V fee material amplitude grade cancel track ca di ga
  have len : vs.length=S+1 := transportCoefficients_length P M L B m U S R
  have eq := normalizedCoefficients_congr Q (normalizedOperator ((b:ℝ):ℂ) P) R L B m U ((b:ℝ):ℂ) S material
  rw [normalizedCoefficients_eq_raw P (fun k a f => stressOperators_scale m H z car conn dir k a f) R M] at eq
  apply local_wave_physical_jet J S m H z u q₀ A v d b small w O op car conn dir sc sg sd C₀ F hc
    (mul_nonneg hc' (pow_nonneg (by positivity) _)) vs len cancel track ca di ga
  intro f mem j
  have order := normalized_degree vs grade ((b:ℝ):ℂ) f mem
  rw [len,Nat.add_sub_cancel] at order
  exact amplitude f (by rw [eq]; exact mem) order j

/-- The physical native coordinate has derivative sqrt(2m)/d. At v≤d its
jet factor stays bounded independently of d. This includes v=d² when d≤1. -/
theorem native_spatial_dilation_price (m : ℝ) (J : ℕ) (d v : Pos) (h : (v:ℝ)≤d) :
    (max 1 ((v:ℝ)*‖((Real.sqrt (2*m)/(d:ℝ)) • ContinuousLinearMap.id ℝ X₀)‖))^J ≤
      (max 1 (Real.sqrt (2*m)))^J := by
  apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) _ _
  apply max_le_max_left
  have sq := Real.sqrt_nonneg (2*m)
  have alpha : 0≤Real.sqrt (2*m)/(d:ℝ) := div_nonneg sq d.property.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg alpha]
  calc
    _ ≤ (v:ℝ)*(Real.sqrt (2*m)/(d:ℝ)) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right alpha ContinuousLinearMap.norm_id_le) v.property.le
    _ ≤ (d:ℝ)*(Real.sqrt (2*m)/(d:ℝ)) := mul_le_mul_of_nonneg_right h alpha
    _ = Real.sqrt (2*m) := by field_simp [d.property.ne']

end SpatialRemainderJets

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
