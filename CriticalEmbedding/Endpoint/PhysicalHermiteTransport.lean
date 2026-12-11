import CriticalEmbedding.Endpoint.PrimaryGaussianTransport
import CriticalEmbedding.Foundations.Phase1.MetricProjection
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The finite primary curl in the original Gaussian polynomial coordinates

Only the creation operators are rotated. Their words are polynomials in the
original real Cartesian variables. The inverse is a polynomial in the
original curl with a finite list of scalar poles. Eigenvectors do not enter
the expression that is to be differentiated in the material parameters.
-/
noncomputable section
open MvPolynomial Set Filter
open scoped Matrix BigOperators ComplexOrder ComplexConjugate Topology ContDiff
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
private abbrev P («ι» : Type*) := MvPolynomial «ι» ℂ

/-- One Cartesian creation operator, on the original polynomial variables. -/
def cartesianCreator (j : «ι») : Module.End ℂ (P «ι») where
  toFun := polynomialCreation j
  map_add' f g := by simp only [polynomialCreation, map_add, mul_add]; ring
  map_smul' r f := by simp only [polynomialCreation, smul_eq_C_mul, pderiv_C_mul, RingHom.id_apply]; ring

/-- The unitary creation direction has its coefficients on the operators,
with no change of the polynomial argument. -/
def creationRow (v : «ι» → ℂ) : Module.End ℂ (P «ι») :=
  ∑ j, v j • cartesianCreator j

theorem creationRow_apply (v : «ι» → ℂ) (f : P «ι») :
    creationRow v f = ∑ j, v j • polynomialCreation j f := by
  simp only [creationRow, LinearMap.sum_apply, LinearMap.smul_apply] <;> rfl

private theorem coordinate_commutator (i j : «ι») (f : P «ι») :
    pderiv i (polynomialCreation j f) =
      polynomialCreation j (pderiv i f) + (if i = j then f else 0) := by
  rw [pderiv_polynomialCreation, add_comm]

private theorem creators_commute (i j : «ι») (f : P «ι») :
    polynomialCreation i (polynomialCreation j f) =
    polynomialCreation j (polynomialCreation i f) := by
  by_cases eq : i=j
  · subst j; rfl
  · simp only [polynomialCreation, map_sub, pderiv_mul, pderiv_X_of_ne eq,
      pderiv_X_of_ne (Ne.symm eq), zero_mul, add_zero, zero_add, pderiv_comm i j]
    ring

private theorem normal_order_commutator (i j t : «ι») (f : P «ι») :
    polynomialCreation j (pderiv i (polynomialCreation t f)) =
      polynomialCreation t (polynomialCreation j (pderiv i f)) +
        (if i=t then polynomialCreation j f else 0) := by
  change cartesianCreator j (pderiv i (polynomialCreation t f)) = _
  rw [coordinate_commutator,map_add]
  have flip : cartesianCreator j (polynomialCreation t (pderiv i f)) =
      polynomialCreation t (polynomialCreation j (pderiv i f)) := creators_commute j t _
  rw [flip]
  by_cases eq : i=t <;> simp [eq,cartesianCreator,polynomialCreation]

/-- Number operator with its vacuum trace and full non-diagonal matrix.
All partial derivatives here are still the ambient real-coordinate
polynomial derivatives, complexified. -/
def shiftedNumber (K : Matrix «ι» «ι» ℂ) : Module.End ℂ (P «ι») :=
  K.trace • LinearMap.id + ∑ i, ∑ j, K i j • ((cartesianCreator j).comp (pderiv i).toLinearMap)

theorem shiftedNumber_apply (K : Matrix «ι» «ι» ℂ) (f : P «ι») :
    shiftedNumber K f = K.trace • f + ∑ i, ∑ j, K i j • polynomialCreation j (pderiv i f) := by
  simp only [shiftedNumber, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply] <;> rfl

private theorem creator_distributes (t : «ι») (K : Matrix «ι» «ι» ℂ) (f : P «ι») :
    polynomialCreation t (shiftedNumber K f) =
      K.trace • polynomialCreation t f +
        ∑ i, ∑ j, K i j • polynomialCreation t (polynomialCreation j (pderiv i f)) := by
  change cartesianCreator t (shiftedNumber K f) = _
  rw [shiftedNumber_apply]
  simp only [map_add, map_smul, map_sum] <;> rfl

theorem shiftedNumber_create (K : Matrix «ι» «ι» ℂ) (t : «ι») (f : P «ι») :
    shiftedNumber K (polynomialCreation t f) =
      polynomialCreation t (shiftedNumber K f) + ∑ j, K t j • polynomialCreation j f := by
  have diagonal : (∑ i, ∑ j, K i j • (if i=t then polynomialCreation j f else 0)) =
      ∑ j, K t j • polynomialCreation j f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [smul_ite]
  rw [shiftedNumber_apply, creator_distributes]
  simp only [normal_order_commutator, smul_add, Finset.sum_add_distrib, diagonal, add_assoc]

theorem shiftedNumber_create_row (K : Matrix «ι» «ι» ℂ) (v : «ι» → ℂ) (f : P «ι») :
    shiftedNumber K (creationRow v f) =
      creationRow v (shiftedNumber K f) + creationRow (v ᵥ* K) f := by
  rw [creationRow_apply, map_sum]
  simp only [map_smul, shiftedNumber_create, smul_add, Finset.sum_add_distrib]
  rw [creationRow_apply, creationRow_apply]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ t, (v t * K t j) • polynomialCreation j f) =
    (∑ t, v t * K t j) • polynomialCreation j f
  rw [Finset.sum_smul]

theorem shiftedNumber_vacuum (K : Matrix «ι» «ι» ℂ) :
    shiftedNumber K (1 : P «ι») = K.trace • 1 := by
  simp [shiftedNumber_apply, pderiv_one, polynomialCreation]

/-- The actual non-diagonal Gaussian differential operator, with its
complex scalar and its sign inherited from the two physical rows. -/
def physicalRowCurl (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) : Module.End ℂ (P «ι») :=
  (gaussianPolynomialDerivative m (U.col 1)).comp (gaussianPolynomialAdjoint m (U.col 0)) -
    (gaussianPolynomialDerivative m (U.col 0)).comp (gaussianPolynomialAdjoint m (U.col 1))

theorem physicalRowCurl_shiftedNumber (m : ℝ) (hm : 0 ≤ m) (U : Matrix «ι» (Fin 2) ℂ) (f : P «ι») :
    physicalRowCurl m U f = (Complex.I*(m:ℂ)) • shiftedNumber (twoColumnOperator U) f := by
  change gaussianPolynomialDerivative m (U.col 1) (gaussianPolynomialAdjoint m (U.col 0) f) -
    gaussianPolynomialDerivative m (U.col 0) (gaussianPolynomialAdjoint m (U.col 1) f) = _
  rw [gaussianPolynomial_curl_trace m hm,polynomialCurlMatrix_eq_twoColumnOperator,
    shiftedNumber_apply]
  simp only [smul_eq_C_mul, Matrix.trace] <;> rfl

/-- The list records successive creations in the supplied unitary row basis. -/
def creationWord (rows : Matrix «ι» «ι» ℂ) : List «ι» → P «ι»
  | [] => 1
  | t::w => creationRow (rows t) (creationWord rows w)

def wordEnergy (e : «ι» → ℂ) : List «ι» → ℂ
  | [] => ∑ i, e i
  | t::w => e t + wordEnergy e w

private def wordOccupations : List «ι» → «ι» → ℕ
  | [] => 0
  | t::w => Pi.single t 1 + wordOccupations w

private theorem occupations_size (w : List «ι») : (∑ i, wordOccupations w i) = w.length := by
  induction w with
  | nil => simp [wordOccupations]
  | cons t w ih =>
    simp [wordOccupations, Pi.single_apply, Finset.sum_add_distrib, ih, Nat.add_comm]

private theorem wordEnergy_eq (e : «ι» → ℂ) (w : List «ι») :
    wordEnergy e w = ∑ i, e i*((wordOccupations w i : ℂ)+1) := by
  induction w with
  | nil => simp [wordEnergy, wordOccupations]
  | cons t w ih =>
    rw [wordEnergy,ih]
    have term (i : «ι») : e i*((wordOccupations (t::w) i : ℂ)+1) =
        (if i=t then e i else 0)+e i*((wordOccupations w i : ℂ)+1) := by
      by_cases h : i=t
      · subst i; simp [wordOccupations,Pi.single_apply,mul_add] <;> ring
      · simp [wordOccupations,Pi.single_apply,h,Ne.symm h]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem creationWord_eigen (K rows : Matrix «ι» «ι» ℂ) (e : «ι» → ℂ)
    (traceEq : K.trace = ∑ i,e i) (eig : ∀ t, rows t ᵥ* K = e t • rows t) (w : List «ι») :
    shiftedNumber K (creationWord rows w) = wordEnergy e w • creationWord rows w := by
  induction w with
  | nil => rw [creationWord,wordEnergy,shiftedNumber_vacuum,traceEq]
  | cons t w ih =>
    rw [creationWord,shiftedNumber_create_row,ih,map_smul,eig]
    have hrow (p : P «ι») : creationRow (e t • rows t) p = e t • creationRow (rows t) p := by
      simp only [creationRow_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    rw [hrow,wordEnergy,add_smul,add_comm]

/-- Span of real-coordinate polynomials that can be reached by words
in the designated creation system, with their total length cut off. -/
def wordSpan (rows : Matrix «ι» «ι» ℂ) («D» : ℕ) : Submodule ℂ (P «ι») :=
  Submodule.span ℂ {f | ∃ w : List «ι», w.length ≤ «D» ∧ creationWord rows w = f}

private theorem word_mem (rows : Matrix «ι» «ι» ℂ) («D» : ℕ) (w : List «ι») (hw : w.length ≤ «D») :
    creationWord rows w ∈ wordSpan rows «D» := Submodule.subset_span ⟨w,hw,rfl⟩

private theorem wordSpan_mono (rows : Matrix «ι» «ι» ℂ) {d e : ℕ} (h : d ≤ e) :
    wordSpan rows d ≤ wordSpan rows e := by
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem creationRow_mem_wordSpan (rows : Matrix «ι» «ι» ℂ) (d : ℕ) (t : «ι») {f : P «ι»}
    (hf : f ∈ wordSpan rows d) : creationRow (rows t) f ∈ wordSpan rows (d+1) := by
  apply (show wordSpan rows d ≤ (wordSpan rows (d+1)).comap (creationRow (rows t)) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem rows (d+1) (t::w) (by simp; omega)

private theorem recombine_row (back rows : Matrix «ι» «ι» ℂ) (h : back*rows=1) (i : «ι») (f : P «ι») :
    polynomialCreation i f = ∑ t, back i t • creationRow (rows t) f := by
  simp only [creationRow_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hsum (j : «ι») : (∑ t,back i t*rows t j) = if i=j then 1 else 0 := by
    change (back*rows) i j = _
    simp [h,Matrix.one_apply]
  simp [hsum,ite_smul]

theorem cartesian_mem_wordSpan (back rows : Matrix «ι» «ι» ℂ) (h : back*rows=1) (d : ℕ) (i : «ι»)
    {f : P «ι»} (hf : f ∈ wordSpan rows d) :
    polynomialCreation i f ∈ wordSpan rows (d+1) := by
  rw [recombine_row back rows h]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (creationRow_mem_wordSpan rows d t hf)

private theorem sum_update_succ (a : «ι» → ℕ) (i : «ι») (n : ℕ) :
    (∑ j, Function.update a i (n+1) j) = (∑ j, Function.update a i n j)+1 := by
  classical
  have h (j : «ι») : Function.update a i (n+1) j =
      Function.update a i n j + (if j=i then 1 else 0) := by
    by_cases hji : j=i
    · subst j; simp
    · simp [Function.update_apply,hji,Ne.symm hji]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem use_tensor_mode (d : ℕ) (a : «ι» → ℕ) (ha : (∑ i, a i) ≤ d) :
    tensorHermiteMode a ∈ restrictTotalDegree «ι» ℂ d := by
  rw [← tensorHermiteMode_span_totalDegree]
  exact Submodule.subset_span ⟨a,ha,rfl⟩

private theorem tensor_vacuum : tensorHermiteMode (fun _ : «ι» => 0) = 1 := by
  simp [tensorHermiteMode,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero]

theorem tensorMode_mem_wordSpan (back rows : Matrix «ι» «ι» ℂ) (invert : back*rows=1)
    (d : ℕ) (a : «ι» → ℕ) (ha : (∑ i, a i) ≤ d) : tensorHermiteMode a ∈ wordSpan rows d := by
  classical
  induction d generalizing a with
  | zero =>
    have all (i : «ι») : a i = 0 := by
      have pos := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [show a = (fun _ => 0) from funext all,tensor_vacuum]
    exact word_mem rows 0 [] le_rfl
  | succ d ih =>
    by_cases old : (∑ i,a i) ≤ d
    · exact wordSpan_mono rows (Nat.le_succ d) (ih _ old)
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! none
      simp [none] at old
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
    let a' := Function.update a i n
    have recover : Function.update a i (n+1) = a := by change a i = n+1 at hn; rw [← hn,Function.update_eq_self]
    have count := sum_update_succ a i n
    rw [recover] at count
    have ht : (∑ j, a' j) ≤ d := by dsimp only [a']; omega
    have raised := cartesian_mem_wordSpan back rows invert d i (ih a' ht)
    change polynomialCreation i (tensorHermiteMode (Function.update a i n)) ∈ _ at raised
    rw [polynomialCreation_tensorHermiteMode, recover, ← smul_eq_C_mul] at raised
    have unit : hermiteStepCoeff n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((wordSpan rows (d+1)).smul_mem_iff unit).1 raised

theorem cartesian_mem_higher_degree (d : ℕ) (i : «ι») {f : P «ι»} (hf : f ∈ restrictTotalDegree «ι» ℂ d) :
    polynomialCreation i f ∈ restrictTotalDegree «ι» ℂ (d+1) := by
  apply (show restrictTotalDegree «ι» ℂ d ≤
    (restrictTotalDegree «ι» ℂ (d+1)).comap (cartesianCreator i) from ?_) hf
  rw [← tensorHermiteMode_span_totalDegree]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change polynomialCreation i (tensorHermiteMode a) ∈ restrictTotalDegree «ι» ℂ (d+1)
  have raise := polynomialCreation_tensorHermiteMode i a (a i)
  rw [Function.update_eq_self] at raise
  rw [raise,← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply use_tensor_mode
  have h := sum_update_succ a i (a i)
  rw [Function.update_eq_self] at h
  rw [h]
  exact Nat.add_le_add_right ha 1

private theorem word_degree (rows : Matrix «ι» «ι» ℂ) (w : List «ι») :
    creationWord rows w ∈ restrictTotalDegree «ι» ℂ w.length := by
  induction w with
  | nil => exact (mem_restrictTotalDegree _ _ _).2 (by simp [creationWord])
  | cons t w ih =>
    rw [creationWord,creationRow_apply,List.length_cons]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (cartesian_mem_higher_degree _ j ih)

/-- A unitary change of creators spans exactly the same finite
polynomial space. The ring variables in this equality never change. -/
theorem wordSpan_eq_degree (back rows : Matrix «ι» «ι» ℂ) (invert : back*rows=1) (d : ℕ) :
    wordSpan rows d = restrictTotalDegree «ι» ℂ d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 (((mem_restrictTotalDegree _ _ _).1 (word_degree rows w)).trans hw)
  · rw [← tensorHermiteMode_span_totalDegree]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact tensorMode_mem_wordSpan back rows invert d a ha

section FilterPolynomial
variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- One factor of the annihilating polynomial, acting on the error. -/
def removePole (T : Module.End ℂ A) (c : ℂ) : Module.End ℂ A :=
  LinearMap.id - c⁻¹ • T

/-- Apply the finite polynomial ∏(1−T/c) without dividing by T. -/
def afterPoles (T : Module.End ℂ A) : List ℂ → Module.End ℂ A
  | [] => LinearMap.id
  | c::cs => (afterPoles T cs).comp (removePole T c)

/-- The divided difference of the annihilating polynomial. All
coefficients are scalar quotients by the already purchased poles. -/
def inverseAtPoles (T : Module.End ℂ A) : List ℂ → Module.End ℂ A
  | [] => 0
  | c::cs => c⁻¹ • LinearMap.id + (inverseAtPoles T cs).comp (removePole T c)

theorem inverseAtPoles_add_error (T : Module.End ℂ A) (poles : List ℂ) (y : A) :
    T (inverseAtPoles T poles y) + afterPoles T poles y = y := by
  induction poles generalizing y with
  | nil => simp [inverseAtPoles,afterPoles]
  | cons c cs ih =>
    change T (c⁻¹ • y+inverseAtPoles T cs (removePole T c y)) + afterPoles T cs (removePole T c y) = y
    rw [map_add,map_smul,add_assoc,ih]
    change c⁻¹ • T y+(y-c⁻¹ • T y) = y
    abel

theorem afterPoles_annihilates_eigen (T : Module.End ℂ A) (poles : List ℂ) {c : ℂ}
    (mem : c ∈ poles) (nonzero : c ≠ 0) {f : A} (eig : T f = c • f) :
    afterPoles T poles f = 0 := by
  induction poles with
  | nil => simp at mem
  | cons a l ih =>
    change afterPoles T l (f-a⁻¹ • T f) = 0
    rw [eig,smul_smul]
    rcases List.mem_cons.mp mem with eq|tail
    · subst a
      rw [inv_mul_cancel₀ nonzero,one_smul,sub_self,map_zero]
    · rw [map_sub,map_smul,ih tail,smul_zero,sub_self]

theorem inverseAtPoles_preserves (T : Module.End ℂ A) (U : Submodule ℂ A)
    (stable : ∀ y ∈ U,T y ∈ U) (poles : List ℂ) {f : A} (hf : f ∈ U) :
    inverseAtPoles T poles f ∈ U := by
  induction poles generalizing f with
  | nil => exact U.zero_mem
  | cons c cs ih =>
    change c⁻¹ • f + inverseAtPoles T cs (f - c⁻¹ • T f) ∈ U
    exact U.add_mem (U.smul_mem _ hf) (ih (U.sub_mem hf (U.smul_mem _ (stable f hf))))

end FilterPolynomial

private theorem physicalEigenframe (U : Matrix «ι» (Fin 2) ℂ) :
    let K := twoColumnOperator U
    let hK := twoColumnOperator_isHermitian U
    let V : Matrix «ι» «ι» ℂ := hK.eigenvectorUnitary
    let e := fun i => (hK.eigenvalues i : ℂ)
    V*Vᴴ=1 ∧ K.trace=∑ i,e i ∧ ∀ t, Vᴴ t ᵥ* K=e t • Vᴴ t := by
  intro K hK V e
  have back : V*Vᴴ=1 := Unitary.coe_mul_star_self hK.eigenvectorUnitary
  have diag := hK.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at diag
  change Vᴴ*K*V = Matrix.diagonal e at diag
  have traceEq : K.trace = ∑ i,e i := calc
    _ = (V*(Vᴴ*K)).trace := by rw [← Matrix.mul_assoc,back,Matrix.one_mul]
    _ = ((Vᴴ*K)*V).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [diag,Matrix.trace_diagonal]
  have rows : Vᴴ*K = Matrix.diagonal e * Vᴴ := calc
    _ = (Vᴴ*K*V)*Vᴴ := by rw [Matrix.mul_assoc (Vᴴ*K) V Vᴴ,back,Matrix.mul_one]
    _ = _ := by rw [diag]
  refine ⟨back,traceEq,?_⟩
  intro t
  ext j
  have hj := congrArg (fun A : Matrix «ι» «ι» ℂ => A t j) rows
  simpa only [Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul] using hj

/-- The entire finite cutoff is invariant under the original, generally
non-diagonal, physical curl. It acts diagonally on the words even though
those are polynomials in the original whitened coordinates. -/
theorem physicalRowCurl_cut (m : ℝ) (hm : 0 ≤ m) (U : Matrix «ι» (Fin 2) ℂ) («D» : ℕ) :
    ∀ f ∈ restrictTotalDegree «ι» ℂ «D», physicalRowCurl m U f ∈ restrictTotalDegree «ι» ℂ «D» := by
  intro f hf
  let V : Matrix «ι» «ι» ℂ := (twoColumnOperator_isHermitian U).eigenvectorUnitary
  obtain ⟨back,htrace,eig⟩ := physicalEigenframe U
  have hspace := wordSpan_eq_degree V Vᴴ back «D»
  rw [← hspace] at hf ⊢
  apply (show wordSpan Vᴴ «D» ≤ (wordSpan Vᴴ «D»).comap (physicalRowCurl m U) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change physicalRowCurl m U (creationWord Vᴴ w) ∈ wordSpan Vᴴ «D»
  rw [physicalRowCurl_shiftedNumber _ hm,creationWord_eigen _ _ _ htrace eig,smul_smul]
  exact Submodule.smul_mem _ _ (word_mem Vᴴ «D» w hw)

/-- List all pairs of finite shifted branch counts in a parameter-independent
order. Repeated values are harmless to the polynomial inverse. -/
def branchPoles (N : ℕ) (m p q : ℝ) : List ℂ :=
  (Finset.univ : Finset (Fin (N+1) × Fin (N+1))).toList.map
    (fun uv => Complex.I*(m:ℂ)*((((uv.1.val:ℝ)+1)*p+((uv.2.val:ℝ)+1)*q : ℝ):ℂ))

private theorem branchPole_mem (N : ℕ) (m p q : ℝ) (u v : ℕ) (hu : u ≤ N) (hv : v ≤ N) :
    Complex.I*(m:ℂ)*((((u:ℝ)+1)*p+((v:ℝ)+1)*q : ℝ):ℂ) ∈ branchPoles N m p q := by
  apply List.mem_map.mpr
  exact ⟨(⟨u,Nat.lt_succ_of_le hu⟩,⟨v,Nat.lt_succ_of_le hv⟩),by simp,rfl⟩

/-- The finite inverse is expressed entirely in the original columns U.
In particular, the formula contains no choice of eigenvectors. -/
def originalCurlInverse («D» : ℕ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) : Module.End ℂ (P «ι») :=
  inverseAtPoles (physicalRowCurl m U) (branchPoles («D»+Fintype.card «ι») m
    (spectralPlus (gramCross U) (gramDet U)) (spectralMinus (gramCross U) (gramDet U)))

theorem originalCurlInverse_spec («D» : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix «ι» (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) :
    let p := spectralPlus (gramCross U) (gramDet U)
    let q := spectralMinus (gramCross U) (gramDet U)
    (∀ u ≤ «D»+Fintype.card «ι», ∀ v ≤ «D»+Fintype.card «ι», ((u : ℝ)+1)*p+((v : ℝ)+1)*q ≠ 0) →
    ∀ f ∈ restrictTotalDegree «ι» ℂ «D»,
      originalCurlInverse «D» m U f ∈ restrictTotalDegree «ι» ℂ «D» ∧
        physicalRowCurl m U (originalCurlInverse «D» m U f) = f := by
  intro p q floor f hf
  let V : Matrix «ι» «ι» ℂ := (twoColumnOperator_isHermitian U).eigenvectorUnitary
  let eigen := fun i => ((twoColumnOperator_isHermitian U).eigenvalues i : ℂ)
  let T := physicalRowCurl m U
  let poles := branchPoles («D»+Fintype.card «ι») m p q
  obtain ⟨back,htrace,eig⟩ := physicalEigenframe U
  refine ⟨inverseAtPoles_preserves T _ (physicalRowCurl_cut m hm.le U «D») poles hf, ?_⟩
  have vanish : restrictTotalDegree «ι» ℂ «D» ≤ (afterPoles T poles).ker := by
    rw [← wordSpan_eq_degree V Vᴴ back «D»]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,v,hv,values⟩ := shifted_occupation_eq U hG «D» (wordOccupations w)
      ((occupations_size w).trans_le hw)
    let c : ℂ := Complex.I*(m:ℂ)*((((u:ℝ)+1)*p+((v:ℝ)+1)*q : ℝ):ℂ)
    have energy : wordEnergy eigen w = ((((u:ℝ)+1)*p+((v:ℝ)+1)*q : ℝ):ℂ) := by
      rw [wordEnergy_eq]
      change (∑ i, (((twoColumnOperator_isHermitian U).eigenvalues i : ℝ):ℂ) *
        (((wordOccupations w i):ℂ)+1)) = _
      exact_mod_cast values
    apply afterPoles_annihilates_eigen T poles (c:=c)
      (branchPole_mem _ m p q u v hu hv) (mul_ne_zero
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'))
        (Complex.ofReal_ne_zero.mpr (floor u hu v hv)))
    rw [show T (creationWord Vᴴ w) = _ from physicalRowCurl_shiftedNumber m hm.le U _,
      creationWord_eigen _ _ _ htrace eig,smul_smul,energy]
  have hzero : afterPoles T poles f = 0 := vanish hf
  have solved := inverseAtPoles_add_error T poles f
  rw [hzero,add_zero] at solved
  exact solved

theorem gaussian_adjoint_mem («D» : ℕ) (m : ℝ) (a : «ι» → ℂ)
    {f : P «ι»} (hf : f ∈ restrictTotalDegree «ι» ℂ «D») :
    gaussianPolynomialAdjoint m a f ∈ restrictTotalDegree «ι» ℂ («D»+1) := by
  change (Real.sqrt (2*m):ℂ) • (∑ i,C (conj (a i))*polynomialCreation i f) ∈ _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (cartesian_mem_higher_degree «D» i hf)

theorem gaussian_derivative_mem («D» : ℕ) (m : ℝ) (a : «ι» → ℂ)
    {f : P «ι»} (hf : f ∈ restrictTotalDegree «ι» ℂ («D»+1)) :
    gaussianPolynomialDerivative m a f ∈ restrictTotalDegree «ι» ℂ «D» := by
  let T := gaussianPolynomialDerivative m a
  apply (show restrictTotalDegree «ι» ℂ («D»+1) ≤ (restrictTotalDegree «ι» ℂ «D»).comap T from ?_) hf
  rw [← tensorHermiteMode_span_totalDegree]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change (Real.sqrt (2*m):ℂ) • (∑ i,C (a i)*pderiv i (tensorHermiteMode b)) ∈ restrictTotalDegree «ι» ℂ «D»
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [← smul_eq_C_mul]
  apply Submodule.smul_mem
  cases eq : b i with
  | zero =>
    have h := pderiv_tensorHermiteMode_vacuum i b
    rw [← eq,Function.update_eq_self] at h
    rw [h]
    exact Submodule.zero_mem _
  | succ k =>
    have h := pderiv_tensorHermiteMode_succ i b k
    rw [← eq,Function.update_eq_self] at h
    rw [h,← smul_eq_C_mul]
    apply Submodule.smul_mem
    apply use_tensor_mode
    have hs := sum_update_succ b i k
    rw [← eq,Function.update_eq_self] at hs
    change (∑ i,b i) ≤ «D»+1 at hb
    omega

section Parameters
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
open scoped ContDiff

/-- Coefficientwise differentiability in the fixed Cartesian monomials;
the parameter may include the center, the angular chart, and shape data. -/
def SmoothCoefficientsOn (Ω : Set Z) (f : Z → P «ι») : Prop :=
  ∀ e, ContDiffOn ℝ ∞ (fun z => (f z).coeff e) Ω

namespace SmoothCoefficientsOn
variable {f g : Z → P «ι»}

theorem const (p : P «ι») : SmoothCoefficientsOn Ω (fun _ => p) :=
  fun _ => contDiffOn_const

theorem add (hf : SmoothCoefficientsOn Ω f) (hg : SmoothCoefficientsOn Ω g) :
    SmoothCoefficientsOn Ω (fun z => f z+g z) := by
  intro e
  exact (hf e).add (hg e)

theorem sub (hf : SmoothCoefficientsOn Ω f) (hg : SmoothCoefficientsOn Ω g) :
    SmoothCoefficientsOn Ω (fun z => f z-g z) := by
  intro e
  simpa only [coeff_sub] using (hf e).sub (hg e)

theorem scale {c : Z → ℂ} (hc : ContDiffOn ℝ ∞ c Ω) (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => c z • f z) := by
  intro e
  simpa only [smul_eq_C_mul,coeff_C_mul] using hc.mul (hf e)

theorem sum {κ : Type*} (s : Finset κ) (p : κ → Z → P «ι») (h : ∀ i ∈ s, SmoothCoefficientsOn Ω (p i)) :
    SmoothCoefficientsOn Ω (fun z => ∑ i ∈ s, p i z) := by
  intro e
  simp only [coeff_sum]
  exact ContDiffOn.sum (fun i hi => h i hi e)

theorem mul (hf : SmoothCoefficientsOn Ω f) (hg : SmoothCoefficientsOn Ω g) :
    SmoothCoefficientsOn Ω (fun z => f z*g z) := by
  intro e
  simp only [coeff_mul]
  exact ContDiffOn.sum (fun t _ => (hf t.1).mul (hg t.2))

theorem pow (hf : SmoothCoefficientsOn Ω f) (j : ℕ) : SmoothCoefficientsOn Ω (fun z => (f z)^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (const (Ω:=Ω) (1:P «ι»))
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem partialDerivative (hf : SmoothCoefficientsOn Ω f) (i : «ι») :
    SmoothCoefficientsOn Ω (fun z => pderiv i (f z)) := by
  intro e
  simpa only [coeff_pderiv] using (hf (e+Finsupp.single i 1)).mul
    (contDiffOn_const (c:=((e i:ℂ)+1)))

theorem creation (hf : SmoothCoefficientsOn Ω f) (i : «ι») :
    SmoothCoefficientsOn Ω (fun z => polynomialCreation i (f z)) :=
  ((const (X i : P «ι»)).mul hf).sub (hf.partialDerivative i)

theorem gaussianDerivative (m : ℝ) {a : Z → «ι» → ℂ} (ha : ∀ i,ContDiffOn ℝ ∞ (fun z => a z i) Ω)
    (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => gaussianPolynomialDerivative m (a z) (f z)) := by
  apply scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (a z i)*pderiv i (f z))
  apply sum
  intro i _
  simpa only [smul_eq_C_mul] using scale (ha i) (hf.partialDerivative i)

theorem gaussianAdjoint (m : ℝ) {a : Z → «ι» → ℂ} (ha : ∀ i,ContDiffOn ℝ ∞ (fun z => a z i) Ω)
    (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => gaussianPolynomialAdjoint m (a z) (f z)) := by
  apply scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (conj (a z i))*polynomialCreation i (f z))
  apply sum
  intro i _
  have hs := scale (Complex.conjCLE.contDiff.comp_contDiffOn (ha i)) (hf.creation i)
  simp only [smul_eq_C_mul] at hs
  exact hs

theorem physicalCurl (m : ℝ) {U : Z → Matrix «ι» (Fin 2) ℂ}
    (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω) (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => physicalRowCurl m (U z) (f z)) := by
  let col := fun j (z : Z) => (U z).col j
  have entry (j : Fin 2) : ∀ i, ContDiffOn ℝ ∞ (fun z => col j z i) Ω := fun i => matrix i j
  have ad₀ := gaussianAdjoint m (a := col 0) (entry 0) hf
  have ad₁ := gaussianAdjoint m (a := col 1) (entry 1) hf
  exact (gaussianDerivative m (a := col 1) (entry 1) ad₀).sub
    (gaussianDerivative m (a := col 0) (entry 0) ad₁)

theorem inverseOnList {T : Z → Module.End ℂ (P «ι»)}
    (acts : ∀ f, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω (fun z => T z (f z)))
    {κ : Type*} (labels : List κ) (pole : κ → Z → ℂ)
    (coef : ∀ j ∈ labels, ContDiffOn ℝ ∞ (pole j) Ω)
    (unit : ∀ j ∈ labels, ∀ z ∈ Ω, pole j z ≠ 0) (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => inverseAtPoles (T z) (labels.map (fun j => pole j z)) (f z)) := by
  induction labels generalizing f with
  | nil => exact const 0
  | cons j l ih =>
    have inv := (coef j (by simp)).inv (unit j (by simp))
    have residual := hf.sub (scale inv (acts f hf))
    exact (scale inv hf).add (ih (fun i hi => coef i (List.mem_cons_of_mem _ hi))
      (fun i hi => unit i (List.mem_cons_of_mem _ hi)) residual)

theorem primitive {T : Z → Module.End ℂ (P «ι»)} {u : Z → P «ι»}
    (acts : ∀ f, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω (fun z => T z (f z)))
    (hu : SmoothCoefficientsOn Ω u) (hf : SmoothCoefficientsOn Ω f) (N k : ℕ) :
    SmoothCoefficientsOn Ω (fun z => slicePrimitive (T z) (u z) N k (f z)) := by
  induction N generalizing k f with
  | zero => exact const 0
  | succ N ih =>
    exact scale contDiffOn_const (((hu.pow (k+1)).mul hf).sub (ih (k:=k+1) (f:=fun z => T z (f z)) (acts _ hf)))

end SmoothCoefficientsOn

private theorem gram_entry_smooth {U : Z → Matrix «ι» (Fin 2) ℂ}
    (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun z => U z i j) Ω) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => twoColumnGram (U z) j k) Ω := by
  change ContDiffOn ℝ ∞ (fun z => ∑ i,conj (U z i j)*U z i k) Ω
  exact ContDiffOn.sum (fun i _ => (Complex.conjCLE.contDiff.comp_contDiffOn (matrix i j)).mul (matrix i k))

theorem physical_branches_smooth {U : Z → Matrix «ι» (Fin 2) ℂ}
    (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (positive : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) :
    ContDiffOn ℝ ∞ (fun z => spectralPlus (gramCross (U z)) (gramDet (U z))) Ω ∧
    ContDiffOn ℝ ∞ (fun z => spectralMinus (gramCross (U z)) (gramDet (U z))) Ω := by
  have im := Complex.imCLM.contDiff.comp_contDiffOn (gram_entry_smooth matrix 0 1)
  have det : ContDiffOn ℝ ∞ (fun z => (twoColumnGram (U z)).det) Ω := by
    simp only [Matrix.det_fin_two]
    exact ((gram_entry_smooth matrix 0 0).mul (gram_entry_smooth matrix 1 1)).sub
      ((gram_entry_smooth matrix 0 1).mul (gram_entry_smooth matrix 1 0))
  have re := Complex.reCLM.contDiff.comp_contDiffOn det
  have root : ContDiffOn ℝ ∞ (fun z => Real.sqrt ((gramCross (U z))^2 + gramDet (U z))) Ω :=
    ((im.pow 2).add re).sqrt (fun z hz => (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (gramDet_pos_of_posDef (U z) (positive z hz))).ne')
  exact ⟨contDiffOn_const.mul (im.add root),contDiffOn_const.mul (im.sub root)⟩

/-- The very inverse used on the full physical polynomial space varies
smoothly through crossings within the zero eigenspace. Only the two
signed branches and the Cartesian material columns are differentiated. -/
theorem originalCurlInverse_smooth («D» : ℕ) (m : ℝ) (hm : 0 < m)
    {U : Z → Matrix «ι» (Fin 2) ℂ} (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (positive : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    let K := «D»+Fintype.card «ι»
    (∀ z ∈ Ω,∀ u ≤ K,∀ v ≤ K,((u:ℝ)+1)*p z+((v:ℝ)+1)*q z ≠ 0) →
    ∀ f, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω (fun z => originalCurlInverse «D» m (U z) (f z)) := by
  intro p q K avoid f hf
  obtain ⟨hp,hq⟩ := physical_branches_smooth matrix positive
  let pole (j : Fin (K+1) × Fin (K+1)) (z : Z) : ℂ :=
    Complex.I*(m:ℂ)*((((j.1.val:ℝ)+1)*p z+((j.2.val:ℝ)+1)*q z : ℝ):ℂ)
  refine SmoothCoefficientsOn.inverseOnList (T:=fun z => physicalRowCurl m (U z))
    (fun f hf => SmoothCoefficientsOn.physicalCurl m matrix hf)
    (Finset.univ : Finset (Fin (K+1) × Fin (K+1))).toList pole ?_ ?_ hf
  · intro t _
    exact contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul hp).add (contDiffOn_const.mul hq)))
  · intro t _ z hz
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne'))
      (Complex.ofReal_ne_zero.mpr (avoid z hz _ (Nat.le_of_lt_succ t.1.isLt) _ (Nat.le_of_lt_succ t.2.isLt)))

end Parameters

/-- The actual finite primitive on the two original columns. The second
integration corrects the first one in its transverse direction. -/
def cartesianPrimitive («D» : ℕ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ)
    (L : Matrix (Fin 2) «ι» ℂ) (f g : P «ι») : P «ι» :=
  let r := gaussianPolynomialDerivative m (U.col 0)
  let s := gaussianPolynomialDerivative m (U.col 1)
  let A := slicePrimitive r (sliceCoordinate m L 0) («D»+1) 0 f
  A+slicePrimitive s (sliceCoordinate m L 1) («D»+1) 0 (g-s A)

theorem cartesianPrimitive_spec («D» : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix «ι» (Fin 2) ℂ)
    (L : Matrix (Fin 2) «ι» ℂ) (dual : L*U=1) (f g : P «ι»)
    (df : f.totalDegree ≤ «D») (dg : g.totalDegree ≤ «D»)
    (closed : gaussianPolynomialDerivative m (U.col 0) g =
      gaussianPolynomialDerivative m (U.col 1) f) :
    let A := cartesianPrimitive «D» m U L f g
    A.totalDegree ≤ «D»+1 ∧ gaussianPolynomialDerivative m (U.col 0) A = f ∧
      gaussianPolynomialDerivative m (U.col 1) A = g := by
  let r := U.col 0
  let s := U.col 1
  let u := sliceCoordinate m L 0
  let v := sliceCoordinate m L 1
  have hr : gaussianPolynomialDerivative m r u = 1 := by
    simpa [r,u] using directional_sliceCoordinate m hm U L dual 0 0
  have hs : gaussianPolynomialDerivative m s v = 1 := by
    simpa [s,v] using directional_sliceCoordinate m hm U L dual 1 1
  have ht : gaussianPolynomialDerivative m r v = 0 := by
    simpa [r,v] using directional_sliceCoordinate m hm U L dual 1 0
  let A := slicePrimitive (gaussianPolynomialDerivative m r) u («D»+1) 0 f
  have hA : gaussianPolynomialDerivative m r A = f := by
    simpa [A] using directional_slice m r hr «D» 0 f df
  have dA : A.totalDegree ≤ «D»+1 := by
    simpa [A,Nat.add_comm] using slice_degree m r u (sliceCoordinate_degree m L 0) («D»+1) 0 f «D» df
  let b := g-gaussianPolynomialDerivative m s A
  have zero : gaussianPolynomialDerivative m r b = 0 := by
    dsimp only [b]
    rw [map_sub,gaussianPolynomialDerivative_commute m r s A,hA,closed,sub_self]
  have db : b.totalDegree ≤ «D» := (mem_restrictTotalDegree _ _ _).1 (Submodule.sub_mem _
    ((mem_restrictTotalDegree _ _ _).2 dg) (gaussian_derivative_mem «D» m s ((mem_restrictTotalDegree _ _ _).2 dA)))
  let B := slicePrimitive (gaussianPolynomialDerivative m s) v («D»+1) 0 b
  have hB : gaussianPolynomialDerivative m s B=b := by
    simpa [B] using directional_slice m s hs «D» 0 b db
  have hBr : gaussianPolynomialDerivative m r B=0 := by
    change gaussianPolynomialDerivative m r (slicePrimitive _ v _ _ b)=0
    rw [directional_slice_commute m s r ht,zero,slice_zero]
  have dB : B.totalDegree ≤ «D»+1 := by
    simpa [B,Nat.add_comm] using slice_degree m s v (sliceCoordinate_degree m L 1) («D»+1) 0 b «D» db
  change (A+B).totalDegree ≤ «D»+1 ∧ gaussianPolynomialDerivative m r (A+B) = _ ∧
    gaussianPolynomialDerivative m s (A+B) = _
  refine ⟨(totalDegree_add _ _).trans (max_le dA dB),by rw [map_add,hA,hBr,add_zero],?_⟩
  rw [map_add,hB]
  dsimp only [b]
  abel

/-- A fixed linear solution recipe on the two physical source
polynomials, usable as a coefficient operator in the Taylor recursion. -/
def transportPair («D» : ℕ) (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (g₁ g₂ : P «ι») : P «ι» × P «ι» :=
  let r := U.col 0
  let s := U.col 1
  let Y := originalCurlInverse «D» m U (gaussianPolynomialDerivative m r g₂-gaussianPolynomialDerivative m s g₁)
  (cartesianPrimitive («D»+1) m U ((twoColumnGram U)⁻¹*Uᴴ)
    (g₁+gaussianPolynomialAdjoint m r Y) (g₂+gaussianPolynomialAdjoint m s Y),Y)

theorem transportPair_spec («D» : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix «ι» (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) :
    let p := spectralPlus (gramCross U) (gramDet U)
    let q := spectralMinus (gramCross U) (gramDet U)
    (∀ u ≤ «D»+Fintype.card «ι», ∀ v ≤ «D»+Fintype.card «ι», ((u:ℝ)+1)*p+((v:ℝ)+1)*q ≠ 0) →
    ∀ g₁ g₂ : P «ι», g₁.totalDegree ≤ «D»+1 → g₂.totalDegree ≤ «D»+1 →
      let pair := transportPair «D» m U g₁ g₂
      pair.2.totalDegree ≤ «D» ∧ pair.1.totalDegree ≤ «D»+2 ∧
        gaussianPolynomialDerivative m (U.col 0) pair.1 - gaussianPolynomialAdjoint m (U.col 0) pair.2 = g₁ ∧
        gaussianPolynomialDerivative m (U.col 1) pair.1 - gaussianPolynomialAdjoint m (U.col 1) pair.2 = g₂ := by
  intro p q floor g₁ g₂ d₁ d₂ pair
  let rhs := gaussianPolynomialDerivative m (U.col 0) g₂ - gaussianPolynomialDerivative m (U.col 1) g₁
  have cut : rhs ∈ restrictTotalDegree «ι» ℂ «D» := Submodule.sub_mem _
    (gaussian_derivative_mem «D» m _ ((mem_restrictTotalDegree _ _ _).2 d₂))
    (gaussian_derivative_mem «D» m _ ((mem_restrictTotalDegree _ _ _).2 d₁))
  obtain ⟨dY,solved⟩ := originalCurlInverse_spec «D» m hm U hG floor rhs cut
  have closed := gaussianPolynomial_corrected_rows_compatible m (U.col 0) (U.col 1) g₁ g₂ pair.2 solved.symm
  have degree (g : P «ι») (dg : g.totalDegree ≤ «D»+1) (j : Fin 2) :
      (g+gaussianPolynomialAdjoint m (U.col j) pair.2).totalDegree ≤ «D»+1 :=
    (mem_restrictTotalDegree _ _ _).1 (Submodule.add_mem _ ((mem_restrictTotalDegree _ _ _).2 dg)
      (gaussian_adjoint_mem «D» m (U.col j) dY))
  have detUnit : IsUnit (twoColumnGram U).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    simpa only [gramDet,hz,Complex.zero_re,lt_self_iff_false] using gramDet_pos_of_posDef U hG
  have left : ((twoColumnGram U)⁻¹*Uᴴ)*U=1 := by
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ detUnit
  obtain ⟨dA,h₁,h₂⟩ := cartesianPrimitive_spec («D»+1) m hm U _ left _ _ (degree g₁ d₁ 0) (degree g₂ d₂ 1) closed
  change gaussianPolynomialDerivative m (U.col 0) pair.1 = _ at h₁
  change gaussianPolynomialDerivative m (U.col 1) pair.1 = _ at h₂
  exact ⟨(mem_restrictTotalDegree _ _ _).1 dY,dA,by rw [h₁,add_sub_cancel_right],by rw [h₂,add_sub_cancel_right]⟩

section SmoothPair
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
open scoped ContDiff

private theorem sliceCoordinate_smooth (m : ℝ) {L : Z → Matrix (Fin 2) «ι» ℂ}
    (hl : ∀ j i,ContDiffOn ℝ ∞ (fun z => L z j i) Ω) (j : Fin 2) :
    SmoothCoefficientsOn Ω (fun z => sliceCoordinate m (L z) j) := by
  apply SmoothCoefficientsOn.scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)⁻¹))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (L z j i)*X i)
  apply SmoothCoefficientsOn.sum
  intro i _
  simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hl j i) (SmoothCoefficientsOn.const (X i : P «ι»))

private theorem gramDual_smooth {U : Z → Matrix «ι» (Fin 2) ℂ}
    (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) (j : Fin 2) (i : «ι») :
    ContDiffOn ℝ ∞ (fun z => ((twoColumnGram (U z))⁻¹*(U z)ᴴ) j i) Ω := by
  let G := fun z => twoColumnGram (U z)
  have entries := gram_entry_smooth matrix
  have det : ContDiffOn ℝ ∞ (fun z => (G z).det) Ω := by
    simp only [Matrix.det_fin_two]
    exact ((entries 0 0).mul (entries 1 1)).sub ((entries 0 1).mul (entries 1 0))
  have detUnit (z : Z) (hz : z ∈ Ω) : (G z).det ≠ 0 := by
    intro zero
    have h := gramDet_pos_of_posDef _ (pos z hz)
    change 0 < (G z).det.re at h
    simpa only [zero,Complex.zero_re,lt_self_iff_false] using h
  change ContDiffOn ℝ ∞ (fun z => ∑ t,(G z)⁻¹ j t*conj (U z i t)) Ω
  apply ContDiffOn.sum
  intro t _
  apply ContDiffOn.mul _ (Complex.conjCLE.contDiff.comp_contDiffOn (matrix i t))
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  apply (det.inv detUnit).mul
  simp only [Matrix.adjugate_fin_two]
  fin_cases j <;> fin_cases t <;> first
    | exact entries _ _
    | exact (entries _ _).neg

/-- Both coefficients of the actual recipe are smooth in the original
material variables and in both right hand sides. -/
theorem transportPair_smooth («D» : ℕ) (m : ℝ) (hm : 0<m)
    {U : Z → Matrix «ι» (Fin 2) ℂ} (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    let K := «D»+Fintype.card «ι»
    (∀ z ∈ Ω,∀ u ≤ K,∀ v ≤ K,((u:ℝ)+1)*p z+((v:ℝ)+1)*q z ≠ 0) →
    ∀ f g : Z → P «ι», SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω g →
      SmoothCoefficientsOn Ω (fun z => (transportPair «D» m (U z) (f z) (g z)).1) ∧
      SmoothCoefficientsOn Ω (fun z => (transportPair «D» m (U z) (f z) (g z)).2) := by
  intro p q K avoid f g hf hg
  have r (t : Fin 2) (H : Z → P «ι») (hH : SmoothCoefficientsOn Ω H) :=
    SmoothCoefficientsOn.gaussianDerivative m (a:= fun z => (U z).col t) (fun i => matrix i t) hH
  have s (t : Fin 2) (H : Z → P «ι») (hH : SmoothCoefficientsOn Ω H) :=
    SmoothCoefficientsOn.gaussianAdjoint m (a:= fun z => (U z).col t) (fun i => matrix i t) hH
  have Y := originalCurlInverse_smooth «D» m hm matrix pos avoid _ ((r 0 g hg).sub (r 1 f hf))
  have hu (t : Fin 2) := sliceCoordinate_smooth m (gramDual_smooth matrix pos) t
  have A := SmoothCoefficientsOn.primitive (r 0) (hu 0) (hf.add (s 0 _ Y)) («D»+2) 0
  have B := SmoothCoefficientsOn.primitive (r 1) (hu 1) ((hg.add (s 1 _ Y)).sub (r 1 _ A)) («D»+2) 0
  exact ⟨A.add B,Y⟩

/-- A fixed compact normalized material menu pays all its Cartesian
coefficients before the physical center and buffer are installed.
Shrinking that same buffer by b costs exactly b⁻ᵏ at material order k. -/
theorem compact_cartesian_jet_fee {κ : Type*} [Fintype κ] (exps : κ → («ι» →₀ ℕ))
    (K : Set Z) (compact : IsCompact K) (inside : K ⊆ Ω) (op : IsOpen Ω)
    (f : Z → P «ι») (smooth : SmoothCoefficientsOn Ω f) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i k, k ≤ J → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun x => (f x).coeff (exps i)) z‖ ≤ C ∧
      ∀ b : {r : ℝ // 0<r}, ∀ c : Z,
        (b:ℝ)^k * ‖iteratedFDeriv ℝ k
          (fun y => (f ((b:ℝ)⁻¹ • (y-c))).coeff (exps i)) (c+(b:ℝ) • z)‖ ≤ C := by
  obtain ⟨C,hC,fee⟩ := CriticalEmbedding.Convergence.exists_compact_coefficient_jet_price
    (fun _ : κ => K) (fun _ => compact) (fun i x => (f x).coeff (exps i))
    (fun i z hz => (smooth _).contDiffAt (op.mem_nhds (inside hz))) 0 J
  refine ⟨C,hC,?_⟩
  intro i k hk z hz
  have price := fee i k hk z hz
  simp only [Nat.add_zero] at price
  refine ⟨price,?_⟩
  intro b c
  let F := fun x => (f x).coeff (exps i)
  let L := GlobalEmbedding.Continuation.slowDilation («D»:=Z) (b:ℝ)⁻¹ (inv_ne_zero b.property.ne')
  have val : ((c+(b:ℝ) • z)-c) = (b:ℝ) • z := by abel
  have raw := GlobalEmbedding.Continuation.iteratedFDeriv_slowDilation F (b:ℝ)⁻¹
    (inv_ne_zero b.property.ne') k ((c+(b:ℝ) • z)-c)
  change (b:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y => (F ∘ L) (y-c)) (c+(b:ℝ) • z)‖ ≤ C
  rw [iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=F ∘ L),raw,val]
  change (b:ℝ)^k*‖((b:ℝ)⁻¹)^k • iteratedFDeriv ℝ k F ((b:ℝ)⁻¹ • ((b:ℝ) • z))‖ ≤ C
  rw [smul_smul,inv_mul_cancel₀ b.property.ne',one_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr b.property.le) _),← mul_assoc,← mul_pow,
    mul_inv_cancel₀ b.property.ne',one_pow,one_mul]
  exact price

end SmoothPair

/-- The measured Gram on a compact set pays the negative spectral branch, the two
original columns, and the dual columns used by the Cartesian primitive. Only the
Gram needs to vary continuously on the parameter set. -/
theorem compact_physical_gram_prices {Z : Type*} [TopologicalSpace Z]
    (K : Set Z) (compact : IsCompact K) (U : Z → Matrix «ι» (Fin 2) ℂ)
    (G : Z → Matrix (Fin 2) (Fin 2) ℂ) (reg : ContinuousOn G K)
    (same : ∀ z ∈ K, twoColumnGram (U z) = G z)
    (pos : ∀ z ∈ K, (G z).PosDef) :
    ∃ floor price : ℝ, 0 < floor ∧ 1 ≤ price ∧ ∀ z ∈ K,
      floor ≤ |spectralMinus (gramCross (U z)) (gramDet (U z))| ∧
      (∑ j : Fin 2, ∑ i : «ι», ‖U z i j‖) ≤ price ∧
      (∑ j : Fin 2, ∑ i : «ι», ‖((twoColumnGram (U z))⁻¹ * (U z)ᴴ) j i‖) ≤ price := by
  classical
  by_cases ne : K.Nonempty
  · have detPos (z : Z) (hz : z ∈ K) : 0 < (G z).det.re := by
      have hG : (twoColumnGram (U z)).PosDef := (same z hz).symm ▸ pos z hz
      simpa only [gramDet, same z hz] using gramDet_pos_of_posDef (U z) hG
    have detNe (z : Z) (hz : z ∈ K) : (G z).det ≠ 0 := by
      intro h
      simpa only [h, Complex.zero_re, lt_self_iff_false] using detPos z hz
    have regInv : ContinuousOn (fun z => (G z)⁻¹) K := by
      intro z hz
      apply (continuousAt_matrix_inv (G z) ?_).comp_continuousWithinAt (reg z hz)
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (detNe z hz)
    let neg := fun z => |spectralMinus ((G z) 0 1).im (G z).det.re|
    have negReg : ContinuousOn neg K := by
      have im := (Complex.continuous_im.comp (continuous_apply_apply (0 : Fin 2) (1 : Fin 2))).comp_continuousOn reg
      have re := (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn reg
      exact (continuousOn_const.mul (im.sub (((im.pow 2).add re).sqrt))).abs
    obtain ⟨u, hu, low⟩ := compact.exists_isMinOn ne negReg
    let fee := fun z => ∑ j : Fin 2, ∑ _i : «ι»,
      (1 + |(G z j j).re| + |((G z)⁻¹ j j).re|)
    have feeReg : ContinuousOn fee K := by
      apply continuousOn_finsetSum
      intro j _
      apply continuousOn_finsetSum
      intro _ _
      have read := Complex.continuous_re.comp (continuous_apply_apply j j :
        Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A j j))
      exact (continuousOn_const.add (read.comp_continuousOn reg).abs).add
        (read.comp_continuousOn regInv).abs
    obtain ⟨cap, upper⟩ := compact.bddAbove_image feeReg
    refine ⟨neg u, max 1 cap, abs_pos.mpr (spectralMinus_neg (detPos u hu)).ne,
      le_max_left _ _, ?_⟩
    intro z hz
    have least : neg u ≤ neg z := low hz
    refine ⟨by simpa only [neg, gramCross, gramDet, same z hz] using least, ?_⟩
    have paid : fee z ≤ max 1 cap := (upper (mem_image_of_mem fee hz)).trans (le_max_right _ _)
    have column (A : Matrix «ι» (Fin 2) ℂ) (i : «ι») (j : Fin 2) :
        ‖A i j‖ ≤ 1 + (twoColumnGram A j j).re := by
      have sq : ‖A i j‖ ^ 2 ≤ (twoColumnGram A j j).re := calc
        _ ≤ ∑ t : «ι», ‖A t j‖ ^ 2 :=
          Finset.single_le_sum (fun t _ => sq_nonneg ‖A t j‖) (Finset.mem_univ i)
        _ = (twoColumnGram A j j).re := by
          change _ = (∑ t : «ι», conj (A t j) * A t j).re
          rw [Complex.re_sum]
          apply Finset.sum_congr rfl
          intro t _
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      nlinarith only [sq, sq_nonneg (‖A i j‖ - 1 / 2)]
    let L := (G z)⁻¹ * (U z)ᴴ
    have left : L * U z = 1 := by
      change (G z)⁻¹ * (U z)ᴴ * U z = 1
      rw [Matrix.mul_assoc, show (U z)ᴴ * U z = G z from same z hz]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (detNe z hz))
    have dual : twoColumnGram Lᴴ = (G z)⁻¹ := by
      change Lᴴᴴ * Lᴴ = _
      rw [Matrix.conjTranspose_conjTranspose,
        show Lᴴ = U z * (G z)⁻¹ by
          rw [show L = (G z)⁻¹ * (U z)ᴴ from rfl, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, (pos z hz).isHermitian.eq],
        ← Matrix.mul_assoc, left, Matrix.one_mul]
    constructor
    · apply le_trans _ paid
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      have h := column (U z) i j
      rw [same z hz] at h
      linarith [le_abs_self (G z j j).re, abs_nonneg (((G z)⁻¹ j j).re)]
    · rw [same z hz]
      apply le_trans _ paid
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      have h := column Lᴴ i j
      rw [dual] at h
      change ‖conj (L j i)‖ ≤ _ at h
      rw [RCLike.norm_conj] at h
      change ‖L j i‖ ≤ _
      linarith [abs_nonneg (G z j j).re, le_abs_self (((G z)⁻¹ j j).re)]
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun z hz => (ne ⟨z, hz⟩).elim⟩

#print axioms compact_physical_gram_prices

/-- One finite reserve on the elected centers supplies the Cartesian
inverse at every site of the same angular neighborhood and at every
lower recursion degree. The denominator list and the polynomial recipe
are the ones used by the differentiable inverse above. -/
theorem compact_original_transport {Z : Type*} [PseudoMetricSpace Z]
    (K : Set Z) (compact : IsCompact K) (U : Z → Matrix «ι» (Fin 2) ℂ)
    («D» : ℕ) (fee : ℝ) (paid : 0 < fee) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    (∀ z ∈ K, ContinuousAt p z) → (∀ z ∈ K, ContinuousAt q z) →
    (∀ z ∈ K,∀ u v : ℕ,fee/((u:ℝ)+1)^2 ≤ |((u:ℝ)+1)*p z+((v:ℝ)+1)*q z|) →
    ∃ radius floor : ℝ, 0<radius ∧ 0<floor ∧
      ∀ z ∈ Metric.cthickening radius K, (twoColumnGram (U z)).PosDef →
        (∀ u ≤ «D»+Fintype.card «ι»,∀ v ≤ «D»+Fintype.card «ι»,
          floor < |((u:ℝ)+1)*p z+((v:ℝ)+1)*q z|) ∧
        ∀ d ≤ «D»,∀ m : ℝ,0<m → ∀ f g : P «ι»,f.totalDegree ≤ d+1 → g.totalDegree ≤ d+1 →
          let pair := transportPair d m (U z) f g
          pair.2.totalDegree ≤ d ∧ pair.1.totalDegree ≤ d+2 ∧
          gaussianPolynomialDerivative m ((U z).col 0) pair.1 -
            gaussianPolynomialAdjoint m ((U z).col 0) pair.2 = f ∧
          gaussianPolynomialDerivative m ((U z).col 1) pair.1 -
            gaussianPolynomialAdjoint m ((U z).col 1) pair.2 = g := by
  intro p q hp hq center
  obtain ⟨radius,floor,hr,hf,reserve⟩ := compact_shifted_divisor_patch K compact p q hp hq fee paid center
    («D»+Fintype.card «ι»)
  refine ⟨radius,floor,hr,hf,?_⟩
  intro z hz hG
  refine ⟨reserve z hz,?_⟩
  intro d hd m hm
  apply transportPair_spec d m hm (U z) hG
  intro u hu v hv eqn
  have pos := reserve z hz u (hu.trans (Nat.add_le_add_right hd _)) v (hv.trans (Nat.add_le_add_right hd _))
  rw [eqn,abs_zero] at pos
  exact (lt_asymm hf pos)

section PhysicalSchwartzCoordinates

open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option synthInstance.maxSize 4096

/-- The real linear and quadratic parts of the physical phase are retained
before whitening. The bilinear form need not be positive or symmetric for
this coordinate change. Its diagonal is the actual quadratic phase. -/
def physicalRealPhase (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : ℝ :=
  ξ x + (1 / 2 : ℝ) * B x x

/-- The harmonic number multiplies the entire real phase. In particular,
changing its sign conjugates both the linear and the quadratic factor. -/
def physicalSchwartzChirp (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : ℂ :=
  Complex.exp (((m * physicalRealPhase ξ B x : ℝ) : ℂ) * Complex.I)

theorem physicalRealPhase_temperate (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) : (physicalRealPhase ξ B).HasTemperateGrowth := by
  have hb : (fun x : X => B x x).HasTemperateGrowth :=
    B.bilinear_hasTemperateGrowth Function.HasTemperateGrowth.id Function.HasTemperateGrowth.id
  have linear : (fun x : X => ξ x).HasTemperateGrowth := ξ.hasTemperateGrowth
  exact linear.add ((Function.HasTemperateGrowth.const (E := X) (1/2:ℝ)).mul hb)

theorem physicalSchwartzChirp_temperate (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) : (physicalSchwartzChirp m ξ B).HasTemperateGrowth := by
  have hp := physicalRealPhase_temperate ξ B
  have hm : (fun x : X => m * physicalRealPhase ξ B x).HasTemperateGrowth := by fun_prop
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hm

@[simp] theorem physicalSchwartzChirp_zero (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : physicalSchwartzChirp 0 ξ B x = 1 := by
  simp [physicalSchwartzChirp]

theorem physicalSchwartzChirp_add (m l : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    physicalSchwartzChirp (m+l) ξ B x =
      physicalSchwartzChirp m ξ B x * physicalSchwartzChirp l ξ B x := by
  simp only [physicalSchwartzChirp, add_mul, Complex.ofReal_add, Complex.exp_add]

@[simp] theorem physicalSchwartzChirp_neg_mul (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    physicalSchwartzChirp (-m) ξ B x * physicalSchwartzChirp m ξ B x = 1 := by
  rw [← physicalSchwartzChirp_add, neg_add_cancel, physicalSchwartzChirp_zero]

@[simp] theorem physicalSchwartzChirp_mul_neg (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    physicalSchwartzChirp m ξ B x * physicalSchwartzChirp (-m) ξ B x = 1 := by
  rw [mul_comm, physicalSchwartzChirp_neg_mul]

theorem physicalSchwartzChirp_conjugate (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    conj (physicalSchwartzChirp m ξ B x) = physicalSchwartzChirp (-m) ξ B x := by
  unfold physicalSchwartzChirp
  rw [neg_mul, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

@[simp] theorem physicalSchwartzChirp_norm (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : ‖physicalSchwartzChirp m ξ B x‖ = 1 := by
  simp [physicalSchwartzChirp, Complex.norm_exp, Complex.mul_re]

/-- Restore the same centre, real whitening, and oscillatory factor to a
Schwartz amplitude. Temperate growth is proved from the actual quadratic
formula; it is not a new assumption on the multiplier. -/
def physicalSchwartzTransport (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) :
    SchwartzMap X ℂ →L[ℂ] SchwartzMap X ℂ :=
  (SchwartzMap.compSubConstCLM ℂ z).comp
    ((SchwartzMap.smulLeftCLM ℂ (physicalSchwartzChirp m ξ B)).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e))

theorem physicalSchwartzTransport_apply (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    physicalSchwartzTransport m ξ B e z f x =
      physicalSchwartzChirp m ξ B (x-z) * f (e (x-z)) := by
  simp only [physicalSchwartzTransport, ContinuousLinearMap.comp_apply,
    SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply (physicalSchwartzChirp_temperate m ξ B),
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]

/-- Undo the original phase before undoing the real linear change. The
order is essential: the inverse chirp is evaluated at the unwhitened point. -/
def physicalSchwartzUntransport (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) :
    SchwartzMap X ℂ →L[ℂ] SchwartzMap X ℂ :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm).comp
    ((SchwartzMap.smulLeftCLM ℂ (physicalSchwartzChirp (-m) ξ B)).comp
      (SchwartzMap.compSubConstCLM ℂ (-z)))

theorem physicalSchwartzUntransport_apply (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    physicalSchwartzUntransport m ξ B e z f x =
      physicalSchwartzChirp (-m) ξ B (e.symm x) * f (e.symm x + z) := by
  simp only [physicalSchwartzUntransport, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (physicalSchwartzChirp_temperate (-m) ξ B),
    SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_eq_mul]

theorem physicalSchwartzUntransport_transport (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) :
    physicalSchwartzUntransport m ξ B e z (physicalSchwartzTransport m ξ B e z f) = f := by
  ext x
  rw [physicalSchwartzUntransport_apply, physicalSchwartzTransport_apply]
  simp only [add_sub_cancel_right, e.apply_symm_apply, ← mul_assoc,
    physicalSchwartzChirp_neg_mul, one_mul]

theorem physicalSchwartzTransport_untransport (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) :
    physicalSchwartzTransport m ξ B e z (physicalSchwartzUntransport m ξ B e z f) = f := by
  ext x
  rw [physicalSchwartzTransport_apply, physicalSchwartzUntransport_apply]
  simp only [e.symm_apply_apply, sub_add_cancel, ← mul_assoc,
    physicalSchwartzChirp_mul_neg, one_mul]

/-- A genuine continuous linear equivalence of the full Schwartz spaces,
with explicit formulas on both sides, including the zero harmonic. -/
def physicalSchwartzCoordinateEquiv (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) :
    SchwartzMap X ℂ ≃L[ℂ] SchwartzMap X ℂ where
  toFun := physicalSchwartzTransport m ξ B e z
  invFun := physicalSchwartzUntransport m ξ B e z
  left_inv := physicalSchwartzUntransport_transport m ξ B e z
  right_inv := physicalSchwartzTransport_untransport m ξ B e z
  map_add' := (physicalSchwartzTransport m ξ B e z).map_add
  map_smul' := (physicalSchwartzTransport m ξ B e z).map_smul
  continuous_toFun := (physicalSchwartzTransport m ξ B e z).continuous
  continuous_invFun := (physicalSchwartzUntransport m ξ B e z).continuous

theorem physicalSchwartzTransport_norm (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    ‖physicalSchwartzTransport m ξ B e z f x‖ = ‖f (e (x-z))‖ := by
  rw [physicalSchwartzTransport_apply, norm_mul, physicalSchwartzChirp_norm, one_mul]

/-- Conjugation is real linear. Treating it as complex linear would change
the physical negative harmonic and is not used in the construction. -/
def physicalSchwartzConjugate : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] theorem physicalSchwartzConjugate_apply (f : SchwartzMap X ℂ) (x : X) :
    physicalSchwartzConjugate f x = conj (f x) := rfl

@[simp] theorem physicalSchwartzConjugate_involution (f : SchwartzMap X ℂ) :
    physicalSchwartzConjugate (physicalSchwartzConjugate f) = f := by
  ext x
  simp

theorem physicalSchwartzConjugate_transport (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) :
    physicalSchwartzConjugate (physicalSchwartzTransport m ξ B e z f) =
      physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f) := by
  ext x
  simp only [physicalSchwartzConjugate_apply, physicalSchwartzTransport_apply,
    map_mul, physicalSchwartzChirp_conjugate]

theorem physicalSchwartzConjugate_iteratedFDeriv (f : SchwartzMap X ℂ) (n : ℕ) (x : X) :
    iteratedFDeriv ℝ n (physicalSchwartzConjugate f) x =
      Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x) := by
  change iteratedFDeriv ℝ n (Complex.conjCLE.toContinuousLinearMap ∘ f) x = _
  exact Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
    f.smooth'.contDiffAt (mod_cast le_top)

private theorem physicalSchwartzConjugate_seminorm_le (f : SchwartzMap X ℂ) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (physicalSchwartzConjugate f) ≤
      SchwartzMap.seminorm ℝ k n f := by
  have hL : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ (1 : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (apply_nonneg _ _)
  intro x
  rw [physicalSchwartzConjugate_iteratedFDeriv]
  calc
    _ ≤ ‖x‖^k * (‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ n f x‖) :=
      mul_le_mul_of_nonneg_left
        (Complex.conjCLE.toContinuousLinearMap.norm_compContinuousMultilinearMap_le _) (by positivity)
    _ ≤ ‖x‖^k * ‖iteratedFDeriv ℝ n f x‖ := by
      gcongr
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ n f x))
    _ ≤ SchwartzMap.seminorm ℝ k n f := SchwartzMap.le_seminorm ℝ k n f x

/-- Every Schwartz seminorm, not just the Gaussian L2 norm, is preserved
by the physical conjugation used to restore a negative harmonic. -/
theorem physicalSchwartzConjugate_seminorm (f : SchwartzMap X ℂ) (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (physicalSchwartzConjugate f) =
      SchwartzMap.seminorm ℝ k n f := by
  apply le_antisymm (physicalSchwartzConjugate_seminorm_le f k n)
  simpa only [physicalSchwartzConjugate_involution] using
    physicalSchwartzConjugate_seminorm_le (physicalSchwartzConjugate f) k n

/-- The actual real directional derivative commutes with conjugation.
The direction may be chosen independently at every spatial point. -/
theorem physicalSchwartzConjugate_fderiv (f : SchwartzMap X ℂ) (x v : X) :
    fderiv ℝ (physicalSchwartzConjugate f) x v = conj (fderiv ℝ f x v) := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (f.hasFDerivAt x)
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f) x v = _
  rw [h.fderiv]
  rfl

/-- Conjugate the actual first-order row with real carrier, direction and
connection coefficients. This switches m to -m without applying the
positive square-root normalization at a negative number. -/
theorem physicalSchwartz_real_stress_conjugate {ν : Type*} [Fintype ν]
    (m : ℝ) (carrier connection : X → ν → ℝ) (direction : X → ν → X)
    (f : ν → SchwartzMap X ℂ) (x : X) :
    conj (∑ j : ν, (Complex.I * (m : ℂ) * (carrier x j : ℂ) * f j x +
      fderiv ℝ (f j) x (direction x j) + (connection x j : ℂ) * f j x)) =
    ∑ j : ν, (Complex.I * ((-m : ℝ) : ℂ) * (carrier x j : ℂ) * physicalSchwartzConjugate (f j) x +
      fderiv ℝ (physicalSchwartzConjugate (f j)) x (direction x j) +
        (connection x j : ℂ) * physicalSchwartzConjugate (f j) x) := by
  simp only [map_sum, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
    physicalSchwartzConjugate_apply, physicalSchwartzConjugate_fderiv, Complex.ofReal_neg]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A positive solution and its genuinely conjugated negative solution
have the same real stress cancellation. No reality assumption is imposed
on the amplitude or on its two complex polarization columns. -/
theorem physicalSchwartz_real_stress_negative {ν : Type*} [Fintype ν]
    (m : ℝ) (carrier connection : X → ν → ℝ) (direction : X → ν → X)
    (f : ν → SchwartzMap X ℂ) (g : X → ℂ)
    (equation : ∀ x, (∑ j : ν, (Complex.I * (m : ℂ) * (carrier x j : ℂ) * f j x +
      fderiv ℝ (f j) x (direction x j) + (connection x j : ℂ) * f j x)) = g x) :
    ∀ x, (∑ j : ν, (Complex.I * ((-m : ℝ) : ℂ) * (carrier x j : ℂ) * physicalSchwartzConjugate (f j) x +
      fderiv ℝ (physicalSchwartzConjugate (f j)) x (direction x j) +
        (connection x j : ℂ) * physicalSchwartzConjugate (f j) x)) = conj (g x) := by
  intro x
  rw [← physicalSchwartz_real_stress_conjugate, equation x]

theorem physicalSchwartz_paired_harmonic_real (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    (physicalSchwartzTransport m ξ B e z f x +
      physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f) x).im = 0 := by
  have h := congrArg (fun u : SchwartzMap X ℂ => u x)
    (physicalSchwartzConjugate_transport m ξ B e z f)
  rw [← h, physicalSchwartzConjugate_apply, Complex.add_im, Complex.conj_im, add_neg_cancel]

theorem physicalSchwartz_paired_harmonic_norm (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    ‖physicalSchwartzTransport m ξ B e z f x +
      physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f) x‖ ≤
      2 * ‖f (e (x-z))‖ := by
  calc
    _ ≤ ‖physicalSchwartzTransport m ξ B e z f x‖ +
      ‖physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f) x‖ := norm_add_le _ _
    _ = 2 * ‖f (e (x-z))‖ := by
      rw [physicalSchwartzTransport_norm, physicalSchwartzTransport_norm,
        physicalSchwartzConjugate_apply, Complex.norm_conj]
      ring

/-- Return to the original real-valued wave. The real and imaginary
polarizations were allowed to be independent throughout the solution;
reality is imposed by the explicit conjugate pair only at this step. -/
def physicalRealSchwartzWave (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) :
    SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℝ :=
  (2 : ℝ) • (SchwartzMap.postcompCLM Complex.reCLM).comp
    ((physicalSchwartzTransport m ξ B e z).restrictScalars ℝ)

theorem physicalRealSchwartzWave_apply (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    physicalRealSchwartzWave m ξ B e z f x =
      2 * (physicalSchwartzTransport m ξ B e z f x).re := rfl

theorem physicalRealSchwartzWave_eq_paired (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    (physicalRealSchwartzWave m ξ B e z f x : ℂ) =
      physicalSchwartzTransport m ξ B e z f x +
        physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f) x := by
  have h := congrArg (fun u : SchwartzMap X ℂ => u x)
    (physicalSchwartzConjugate_transport m ξ B e z f)
  rw [← h, physicalSchwartzConjugate_apply, physicalRealSchwartzWave_apply]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re]
    ring
  · simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im, add_neg_cancel]

theorem physicalRealSchwartzWave_norm (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    ‖physicalRealSchwartzWave m ξ B e z f x‖ ≤ 2 * ‖f (e (x-z))‖ := by
  rw [← Complex.norm_real, physicalRealSchwartzWave_eq_paired]
  exact physicalSchwartz_paired_harmonic_norm m ξ B e z f x

theorem physicalRealSchwartzWave_hasSum {J : Type*} (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : J → SchwartzMap X ℂ) (g : SchwartzMap X ℂ) (h : HasSum f g) :
    HasSum (fun j => physicalRealSchwartzWave m ξ B e z (f j))
      (physicalRealSchwartzWave m ξ B e z g) := by
  have ht := ((physicalRealSchwartzWave m ξ B e z).continuous.tendsto g).comp h
  simp only [Function.comp_def, map_sum] at ht
  exact ht

/-- The same convergent Schwartz expansion survives restoration of the
physical coordinate and phase. This uses convergence in the full Schwartz
topology, so every spatial derivative and polynomial weight is retained. -/
theorem physicalSchwartzTransport_hasSum {J : Type*} (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : J → SchwartzMap X ℂ) (g : SchwartzMap X ℂ) (h : HasSum f g) :
    HasSum (fun j => physicalSchwartzTransport m ξ B e z (f j))
      (physicalSchwartzTransport m ξ B e z g) := by
  have ht := ((physicalSchwartzTransport m ξ B e z).continuous.tendsto g).comp h
  simp only [Function.comp_def, map_sum] at ht
  exact ht

theorem physicalSchwartzConjugate_hasSum {J : Type*}
    (f : J → SchwartzMap X ℂ) (g : SchwartzMap X ℂ) (h : HasSum f g) :
    HasSum (fun j => physicalSchwartzConjugate (f j)) (physicalSchwartzConjugate g) := by
  have ht := ((physicalSchwartzConjugate (X := X)).continuous.tendsto g).comp h
  simp only [Function.comp_def, map_sum] at ht
  exact ht

theorem physicalSchwartzTransport_conjugate_hasSum {J : Type*} (m : ℝ)
    (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X)
    (f : J → SchwartzMap X ℂ) (g : SchwartzMap X ℂ) (h : HasSum f g) :
    HasSum (fun j => physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate (f j)))
      (physicalSchwartzConjugate (physicalSchwartzTransport m ξ B e z g)) := by
  rw [physicalSchwartzConjugate_transport]
  exact physicalSchwartzTransport_hasSum (-m) ξ B e z _ _ (physicalSchwartzConjugate_hasSum f g h)

/-- A continuous operator on the actual Schwartz space has a finite
seminorm receipt for each requested output seminorm. The receipt is
chosen before the input amplitude and works for every such amplitude. -/
theorem physicalSchwartz_finite_seminorm_price
    (T : SchwartzMap X ℂ →L[ℝ] SchwartzMap X ℂ) (k n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ≥0, C ≠ 0 ∧
      ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (T f) ≤
          (C • s.sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  let q := (SchwartzMap.seminorm ℝ k n).comp T.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℝ X ℂ).continuous_seminorm (k,n)).comp T.continuous
  obtain ⟨s,C,hC,bound⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ X ℂ) q hq
  exact ⟨s,C,hC,fun f => bound f⟩

/-- Both directions of the genuine physical coordinate change have
finite prices. These are prices for fixed physical data; a later compact
material argument must still purchase uniformity in those data. -/
theorem physicalSchwartzCoordinateEquiv_finite_prices (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) (k n : ℕ) :
    (∃ s : Finset (ℕ × ℕ), ∃ C : ℝ≥0, C ≠ 0 ∧
      ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport m ξ B e z f) ≤
          (C • s.sup (schwartzSeminormFamily ℝ X ℂ)) f) ∧
    (∃ s : Finset (ℕ × ℕ), ∃ C : ℝ≥0, C ≠ 0 ∧
      ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzUntransport m ξ B e z f) ≤
          (C • s.sup (schwartzSeminormFamily ℝ X ℂ)) f) := by
  exact ⟨physicalSchwartz_finite_seminorm_price
    ((physicalSchwartzTransport m ξ B e z).restrictScalars ℝ) k n,
    physicalSchwartz_finite_seminorm_price
      ((physicalSchwartzUntransport m ξ B e z).restrictScalars ℝ) k n⟩

/-- The same positive receipt bounds the negative harmonic, because the
input conjugation preserves every input seminorm and commutes with the
actual physical coordinate change. -/
theorem physicalSchwartz_signed_seminorm_price (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z : X) (k n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ≥0, C ≠ 0 ∧
      ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport m ξ B e z f) ≤
          (C • s.sup (schwartzSeminormFamily ℝ X ℂ)) f ∧
        SchwartzMap.seminorm ℝ k n
          (physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f)) ≤
          (C • s.sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨s,C,hC,bound⟩ := (physicalSchwartzCoordinateEquiv_finite_prices m ξ B e z k n).1
  refine ⟨s,C,hC,fun f => ⟨bound f,?_⟩⟩
  rw [← physicalSchwartzConjugate_transport, physicalSchwartzConjugate_seminorm]
  exact bound f

#print axioms physicalSchwartzCoordinateEquiv
#print axioms physicalSchwartzConjugate_seminorm
#print axioms physicalSchwartz_real_stress_negative
#print axioms physicalSchwartzTransport_conjugate_hasSum
#print axioms physicalSchwartz_signed_seminorm_price
#print axioms physicalRealSchwartzWave_eq_paired
#print axioms physicalRealSchwartzWave_hasSum


/-- Spatial differentiation of a fixed parameter slice is a restriction of
the joint derivative. The inclusion has operator norm at most one. -/
private theorem physicalSchwartz_fixed_parameter_jet {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (f : Q × X → ℂ)
    (reg : ContDiff ℝ ∞ f) (p : Q) (x : X) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f (p,y)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (p,x)‖ := by
  let L : X →L[ℝ] Q × X := ContinuousLinearMap.inr ℝ Q X
  let g : Q × X → ℂ := fun y => f ((p,0)+y)
  have sg : ContDiff ℝ ∞ g := reg.comp (contDiff_const.add contDiff_id)
  have eqn : g ∘ L = fun y => f (p,y) := by
    funext y
    simp [g,L,Function.comp_def]
  have tr : iteratedFDeriv ℝ n g (L x) = iteratedFDeriv ℝ n f (p,x) := by
    simpa only [g,L,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]
      using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) n (p,0) (L x)
  have jet := L.iteratedFDeriv_comp_right sg x (i := n) (by simp)
  rw [eqn,tr] at jet
  rw [jet]
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp [L]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (p,x)‖ * ∏ _i : Fin n, ‖L‖ :=
      (iteratedFDeriv ℝ n f (p,x)).norm_compContinuousLinearMap_le _
    _ ≤ ‖iteratedFDeriv ℝ n f (p,x)‖ * 1 := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        pow_le_one₀ (n := n) (norm_nonneg L) hL
    _ = _ := mul_one _

/-- A joint temperate-growth estimate pays all fixed-parameter slices on
a prescribed bounded set, before a slice or an input amplitude is chosen. -/
private theorem physicalSchwartz_bounded_slice_growth {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (f : Q × X → ℂ)
    (hf : f.HasTemperateGrowth) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Q, ‖p‖ ≤ R →
      ∀ j ≤ N, ∀ x : X,
        ‖iteratedFDeriv ℝ j (fun y => f (p,y)) x‖ ≤ C*(1+‖x‖)^l := by
  obtain ⟨l,A,hA,paid⟩ := hf.norm_iteratedFDeriv_le_uniform N
  refine ⟨l,A*(1+R)^l,by positivity,?_⟩
  intro p hp j hj x
  have prod : ‖(p,x)‖ ≤ R+‖x‖ := by
    rw [Prod.norm_def]
    exact max_le (hp.trans (le_add_of_nonneg_right (norm_nonneg x)))
      (le_add_of_nonneg_left hR)
  have grow : 1+‖(p,x)‖ ≤ (1+R)*(1+‖x‖) := by
    nlinarith only [prod,mul_nonneg hR (norm_nonneg x)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f (p,x)‖ :=
      physicalSchwartz_fixed_parameter_jet f hf.1 p x j
    _ ≤ A*(1+‖(p,x)‖)^l := paid j hj (p,x)
    _ ≤ A*((1+R)*(1+‖x‖))^l := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) grow l) hA
    _ = (A*(1+R)^l)*(1+‖x‖)^l := by rw [mul_pow]; ring

/-- The actual scalar, covector, quadratic form and centre of the chirp. -/
abbrev PhysicalChirpData (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℝ × (X →L[ℝ] ℝ) × (X →L[ℝ] X →L[ℝ] ℝ) × X

private theorem projection_growth (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : U →L[ℝ] V) :
    Function.HasTemperateGrowth (fun p : U => L p) :=
  L.hasTemperateGrowth

private theorem difference_growth (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L M : U →L[ℝ] V) :
    Function.HasTemperateGrowth (fun p : U => L p - M p) :=
  (L-M).hasTemperateGrowth

private theorem evaluation_growth (U V W : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : U → V →L[ℝ] W) (v : U → V)
    (hL : L.HasTemperateGrowth) (hv : v.HasTemperateGrowth) :
    Function.HasTemperateGrowth (fun p : U => L p (v p)) :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).bilinear_hasTemperateGrowth hL hv

def jointPhysicalSchwartzChirp (p : PhysicalChirpData X × X) : ℂ :=
  physicalSchwartzChirp p.1.1 p.1.2.1 p.1.2.2.1 (p.2-p.1.2.2.2)

/-- Joint temperateness follows from the original quadratic formula,
including the centre, rather than from an assumed family estimate. -/
theorem jointPhysicalSchwartzChirp_temperate :
    (jointPhysicalSchwartzChirp (X := X)).HasTemperateGrowth := by
  let v := fun p : PhysicalChirpData X × X => p.2-p.1.2.2.2
  let src := ContinuousLinearMap.fst ℝ (PhysicalChirpData X) X
  let arg := ContinuousLinearMap.snd ℝ (PhysicalChirpData X) X
  let tail := (ContinuousLinearMap.snd ℝ ℝ ((X →L[ℝ] ℝ) × (X →L[ℝ] X →L[ℝ] ℝ) × X)).comp src
  let pair := (ContinuousLinearMap.snd ℝ (X →L[ℝ] ℝ) ((X →L[ℝ] X →L[ℝ] ℝ) × X)).comp tail
  let center := (ContinuousLinearMap.snd ℝ (X →L[ℝ] X →L[ℝ] ℝ) X).comp pair
  have hv : v.HasTemperateGrowth := difference_growth (PhysicalChirpData X × X) X arg center
  let covector := (ContinuousLinearMap.fst ℝ (X →L[ℝ] ℝ) ((X →L[ℝ] X →L[ℝ] ℝ) × X)).comp tail
  let form := (ContinuousLinearMap.fst ℝ (X →L[ℝ] X →L[ℝ] ℝ) X).comp pair
  let scalar := (ContinuousLinearMap.fst ℝ ℝ ((X →L[ℝ] ℝ) × (X →L[ℝ] X →L[ℝ] ℝ) × X)).comp src
  have hξ := projection_growth (PhysicalChirpData X × X) (X →L[ℝ] ℝ) covector
  have hB := projection_growth (PhysicalChirpData X × X) (X →L[ℝ] X →L[ℝ] ℝ) form
  have hm : (fun p : PhysicalChirpData X × X => p.1.1).HasTemperateGrowth :=
    projection_growth (PhysicalChirpData X × X) ℝ scalar
  have hlin : (fun p : PhysicalChirpData X × X => p.1.2.1 (v p)).HasTemperateGrowth :=
    evaluation_growth (PhysicalChirpData X × X) X ℝ (fun p => p.1.2.1) v hξ hv
  have hfirst : (fun p : PhysicalChirpData X × X => p.1.2.2.1 (v p)).HasTemperateGrowth :=
    evaluation_growth (PhysicalChirpData X × X) X (X →L[ℝ] ℝ) (fun p => p.1.2.2.1) v hB hv
  have hquad : (fun p : PhysicalChirpData X × X => p.1.2.2.1 (v p) (v p)).HasTemperateGrowth :=
    evaluation_growth (PhysicalChirpData X × X) X ℝ (fun p => p.1.2.2.1 (v p)) v hfirst hv
  have phase : (fun p : PhysicalChirpData X × X =>
      p.1.1*(p.1.2.1 (v p)+(1/2:ℝ)*p.1.2.2.1 (v p) (v p))).HasTemperateGrowth := by
    exact hm.mul (hlin.add ((Function.HasTemperateGrowth.const (E := PhysicalChirpData X × X) (1/2:ℝ)).mul hquad))
  exact Complex.hasTemperateGrowth_exp_mul_I.comp phase

theorem physicalSchwartzChirp_uniform_growth (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ∀ j ≤ N, ∀ x : X,
        ‖iteratedFDeriv ℝ j (fun y => physicalSchwartzChirp m ξ B (y-z)) x‖ ≤
          C*(1+‖x‖)^l := by
  obtain ⟨l,C,hC,paid⟩ := physicalSchwartz_bounded_slice_growth
    (jointPhysicalSchwartzChirp (X := X)) jointPhysicalSchwartzChirp_temperate R hR N
  exact ⟨l,C,hC,fun m ξ B z hp j hj x => paid (m,ξ,B,z) hp j hj x⟩

/-- The affine part of the same physical coordinate restoration. -/
def physicalSchwartzAffine (e : X ≃L[ℝ] X) (z : X) :
    SchwartzMap X ℂ →L[ℂ] SchwartzMap X ℂ :=
  (SchwartzMap.compSubConstCLM ℂ z).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)

@[simp] theorem physicalSchwartzAffine_apply (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) :
    physicalSchwartzAffine e z f x = f (e (x-z)) := rfl

theorem physicalSchwartzAffine_jet (e : X ≃L[ℝ] X) (z : X)
    (f : SchwartzMap X ℂ) (x : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (physicalSchwartzAffine e z f) x‖ ≤
      ‖e.toContinuousLinearMap‖^j * ‖iteratedFDeriv ℝ j f (e (x-z))‖ := by
  change ‖iteratedFDeriv ℝ j (fun y => (f ∘ e) (y-z)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  erw [e.toContinuousLinearMap.iteratedFDeriv_comp_right f.smooth' (x-z) (i := j) (by simp)]
  have bound := (iteratedFDeriv ℝ j f (e (x-z))).norm_compContinuousLinearMap_le
      (fun _ : Fin j => e.toContinuousLinearMap)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at bound
  rw [mul_comm (‖e.toContinuousLinearMap‖^j)]
  exact bound

private theorem physicalSchwartz_affine_weight (R : ℝ) (hR : 0 ≤ R)
    (e : X ≃L[ℝ] X) (z x : X)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ R) (hz : ‖z‖ ≤ R) :
    1+‖x‖ ≤ (1+R)*(1+‖e (x-z)‖) := by
  have eqn : x = e.symm (e (x-z))+z := by simp
  have bound : ‖x‖ ≤ R*‖e (x-z)‖+R := by
    calc
      ‖x‖ = ‖e.symm (e (x-z))+z‖ := congrArg norm eqn
      _ ≤ ‖e.symm (e (x-z))‖+‖z‖ := norm_add_le _ _
      _ ≤ R*‖e (x-z)‖+R := add_le_add
        ((e.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hei (norm_nonneg _))) hz
  nlinarith only [bound,norm_nonneg (e (x-z))]

/-- One finite rectangular seminorm budget works for every physical datum
in the prescribed bounded family. Its exponent and fee precede the
scalar, phase, centre, real whitening and Schwartz amplitude. -/
theorem physicalSchwartzTransport_uniform_prices (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport m ξ B e z f) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  have hRp : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨l,A,hA,growth⟩ := physicalSchwartzChirp_uniform_growth (X := X) R hRp n
  let H : ℝ := (n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k)*2^(l+k)
  refine ⟨l,((n:ℝ)+1)*H,by dsimp only [H]; positivity,?_⟩
  intro m ξ B e z hdata he hei f
  have hz : ‖z‖ ≤ R := by
    simp only [Prod.norm_def] at hdata
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hdata))
  let Q := ((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  let g := physicalSchwartzAffine e z f
  let a := fun x : X => physicalSchwartzChirp m ξ B (x-z)
  have ha : a.HasTemperateGrowth :=
    (physicalSchwartzChirp_temperate m ξ B).comp (by fun_prop)
  have same : (physicalSchwartzTransport m ξ B e z f : X → ℂ) =
      fun x => a x*g x := by
    funext x
    exact physicalSchwartzTransport_apply m ξ B e z f x
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by dsimp only [H]; positivity)
  intro x
  let y := e (x-z)
  have point (j : ℕ) (hj : j ≤ n) :
      (1+‖y‖)^(l+k)*‖iteratedFDeriv ℝ j f y‖ ≤ 2^(l+k)*Q :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (l+k,n)) (k := l+k) (n := j) le_rfl hj f y
  have derivative (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ R^n*‖iteratedFDeriv ℝ j f y‖ := by
    apply (physicalSchwartzAffine_jet e z f x j).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg e.toContinuousLinearMap) he j).trans
      (pow_le_pow_right₀ hR hj)
  have weight : ‖x‖^k*(1+‖x‖)^l ≤ (1+R)^(l+k)*(1+‖y‖)^(l+k) := by
    calc
      _ ≤ (1+‖x‖)^k*(1+‖x‖)^l := by gcongr; exact le_add_of_nonneg_left zero_le_one
      _ = (1+‖x‖)^(l+k) := by rw [pow_add]; ring
      _ ≤ ((1+R)*(1+‖y‖))^(l+k) :=
        pow_le_pow_left₀ (by positivity) (physicalSchwartz_affine_weight R hRp e z x hei hz) _
      _ = _ := mul_pow _ _ _
  have term (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖x‖^k*((n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*
        ‖iteratedFDeriv ℝ (n-i) g x‖) ≤ H*Q := by
    have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
    have hc : (n.choose i:ℝ) ≤ (n.choose (n/2):ℝ) := by exact_mod_cast i.choose_le_middle n
    have hg := growth m ξ B z hdata i hin x
    have hd := derivative (n-i) (Nat.sub_le n i)
    calc
      _ ≤ ‖x‖^k*((n.choose (n/2):ℝ)*(A*(1+‖x‖)^l)*
          (R^n*‖iteratedFDeriv ℝ (n-i) f y‖)) := by
        gcongr
      _ = ((n.choose (n/2):ℝ)*A*R^n)*
          (‖x‖^k*(1+‖x‖)^l)*‖iteratedFDeriv ℝ (n-i) f y‖ := by ring
      _ ≤ ((n.choose (n/2):ℝ)*A*R^n)*
          ((1+R)^(l+k)*(1+‖y‖)^(l+k))*‖iteratedFDeriv ℝ (n-i) f y‖ := by
        gcongr
      _ = ((n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k))*
          ((1+‖y‖)^(l+k)*‖iteratedFDeriv ℝ (n-i) f y‖) := by ring
      _ ≤ ((n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k))*(2^(l+k)*Q) := by
        apply mul_le_mul_of_nonneg_left (point (n-i) (Nat.sub_le n i))
        positivity
      _ = H*Q := by dsimp only [H]; ring
  rw [same]
  calc
    _ ≤ ‖x‖^k*∑ i ∈ Finset.range (n+1),
        (n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*‖iteratedFDeriv ℝ (n-i) g x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le ha.1 g.smooth' x (n := n) (by simp))
        (pow_nonneg (norm_nonneg x) k)
    _ = ∑ i ∈ Finset.range (n+1), ‖x‖^k*
        ((n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*‖iteratedFDeriv ℝ (n-i) g x‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), H*Q := Finset.sum_le_sum term
    _ = ((n:ℝ)+1)*H*Q := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

/-- Bound the actual forcing after undoing the centred physical chart used
by the two Hermite rows. The chirp is removed in the physical variable
before composition with the inverse whitening. -/
theorem physicalSchwartzUntransport_centered_uniform_prices
    (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
        ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzUntransport m ξ B e 0 f) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨l,A,hA,paid⟩ := physicalSchwartzTransport_uniform_prices (X := X) R hR k n
  have hRp : 0 ≤ R := zero_le_one.trans hR
  refine ⟨l,R^(k+n)*A,by positivity,?_⟩
  intro m ξ B e hp he hei f
  let idE := ContinuousLinearEquiv.refl ℝ X
  have hid : ‖idE.toContinuousLinearMap‖ ≤ R := by
    apply le_trans _ hR
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [idE]
  let g := physicalSchwartzTransport (-m) ξ B idE 0 f
  have factor : physicalSchwartzUntransport m ξ B e 0 f = physicalSchwartzAffine e.symm 0 g := by
    ext x
    simp [g,idE,physicalSchwartzUntransport_apply,physicalSchwartzTransport_apply]
  have chirpPrice := paid (-m) ξ B idE 0 (by simpa only [Prod.norm_def,norm_neg] using hp)
    hid (show ‖idE.symm.toContinuousLinearMap‖ ≤ R from hid) f
  let Q := ((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  rw [factor]
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by change 0 ≤ R^(k+n)*A*Q; positivity)
  intro x
  have hx : ‖x‖ ≤ R*‖e.symm x‖ := by
    calc
      ‖x‖ = ‖e (e.symm x)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖*‖e.symm x‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ R*‖e.symm x‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hd := physicalSchwartzAffine_jet e.symm 0 g x n
  rw [sub_zero] at hd
  have grad := hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hei n) (norm_nonneg _))
  calc
    _ ≤ (R*‖e.symm x‖)^k * (R^n*‖iteratedFDeriv ℝ n g (e.symm x)‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) grad (norm_nonneg _) (by positivity)
    _ = R^(k+n)*(‖e.symm x‖^k*‖iteratedFDeriv ℝ n g (e.symm x)‖) := by
      rw [mul_pow,pow_add]
      ring
    _ ≤ R^(k+n)*(A*Q) := mul_le_mul_of_nonneg_left
      ((SchwartzMap.le_seminorm ℝ k n g (e.symm x)).trans chirpPrice) (pow_nonneg hRp _)
    _ = _ := by change R^(k+n)*(A*Q) = R^(k+n)*A*Q; ring

/-- Price the source of the centred Hermite inverse from its physical jets.
The mask is supported within radius `b` of `c`, so the scaled source can
occupy a ball of radius `b/d` in the oscillator variable. -/
theorem physicalSchwartzRescaledSource_rectangle (k n : ℕ) (c : X) (d b : ℝ)
    (hd : 0 < d) (source : X → ℂ) (f : SchwartzMap X ℂ)
    (read : ∀ y, f y = source (c+d • y)) (support : tsupport source ⊆ Metric.closedBall c b)
    (M : ℝ) (hM : 0 ≤ M)
    (jets : ∀ j ≤ n, ∀ x ∈ tsupport source, d^j*‖iteratedFDeriv ℝ j source x‖ ≤ M) :
    ((Finset.Iic (k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f ≤
      (max 1 (b/d))^k*M := by
  let shifted := fun x : X => source (c+x)
  let L := GlobalEmbedding.Continuation.slowDilation («D» := X) d hd.ne'
  have eqn : (f : X → ℂ) = shifted ∘ L := funext read
  have scale (j : ℕ) (y : X) :
      ‖iteratedFDeriv ℝ j (f : X → ℂ) y‖ = d^j*‖iteratedFDeriv ℝ j source (c+d • y)‖ := by
    rw [eqn,GlobalEmbedding.Continuation.iteratedFDeriv_slowDilation shifted d hd.ne' j y]
    change ‖d^j • iteratedFDeriv ℝ j (fun x => source (c+x)) (d • y)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hd.le j),
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := source) j c (d • y)]
  have large : 1 ≤ max 1 (b/d) := le_max_left _ _
  have paid : 0 ≤ (max 1 (b/d))^k*M := mul_nonneg (pow_nonneg (zero_le_one.trans large) _) hM
  apply Seminorm.finset_sup_apply_le paid
  rintro ⟨w,j⟩ ij
  have orders := Finset.mem_Iic.mp ij
  change SchwartzMap.seminorm ℝ w j f ≤ _
  apply SchwartzMap.seminorm_le_bound ℝ w j f paid
  intro y
  rw [scale]
  by_cases inside : c+d • y ∈ tsupport source
  · have fit := Metric.mem_closedBall.mp (support inside)
    rw [dist_eq_norm,show c+d • y-c=d • y by abel,norm_smul,Real.norm_of_nonneg hd.le] at fit
    have radial : ‖y‖ ≤ b/d := (le_div_iff₀ hd).2 (by simpa only [mul_comm] using fit)
    have weight := (pow_le_pow_left₀ (norm_nonneg _) (radial.trans (le_max_right _ _)) w).trans
      (pow_le_pow_right₀ large orders.1)
    exact mul_le_mul weight (jets j orders.2 _ inside)
      (mul_nonneg (pow_nonneg hd.le _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans large) _)
  · have gone : iteratedFDeriv ℝ j source (c+d • y) = 0 := by
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        ((notMem_tsupport_iff_eventuallyEq.mp inside).iteratedFDeriv ℝ j).eq_of_nhds
    simpa only [gone,norm_zero,mul_zero] using paid

/-- The negative harmonic uses the very same budget and original positive
amplitude. No second parameter purchase is made after conjugation. -/
theorem physicalSchwartzTransport_uniform_signed_prices (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport m ξ B e z f) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f ∧
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f)) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨l,C,hC,paid⟩ := physicalSchwartzTransport_uniform_prices (X := X) R hR k n
  refine ⟨l,C,hC,?_⟩
  intro m ξ B e z hp he hei f
  refine ⟨paid m ξ B e z hp he hei f,?_⟩
  rw [← physicalSchwartzConjugate_transport,physicalSchwartzConjugate_seminorm]
  exact paid m ξ B e z hp he hei f

/-- A bounded real normalization, including a separately purchased
Jacobian factor, is paid before selecting the physical data. -/
theorem physicalSchwartzTransport_uniform_scaled_prices (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        ∀ a : ℝ, |a| ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (a • physicalSchwartzTransport m ξ B e z f) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f ∧
        SchwartzMap.seminorm ℝ k n
          (a • physicalSchwartzTransport (-m) ξ B e z (physicalSchwartzConjugate f)) ≤
          C*((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨l,A,hA,paid⟩ := physicalSchwartzTransport_uniform_signed_prices (X := X) R hR k n
  have hRp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨l,R*(A+1),mul_pos hRp (by linarith),?_⟩
  intro m ξ B e z hp he hei a ha f
  let Q := ((Finset.Iic (l+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have scale (u : SchwartzMap X ℂ) (hu : SchwartzMap.seminorm ℝ k n u ≤ A*Q) :
      SchwartzMap.seminorm ℝ k n (a • u) ≤ (R*(A+1))*Q := by
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    calc
      _ ≤ R*(A*Q) := mul_le_mul ha hu (apply_nonneg _ _) hRp.le
      _ ≤ R*((A+1)*Q) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hQ) hRp.le
      _ = _ := by ring
  exact ⟨scale _ (paid m ξ B e z hp he hei f).1,scale _ (paid m ξ B e z hp he hei f).2⟩

#print axioms jointPhysicalSchwartzChirp_temperate
#print axioms physicalSchwartzChirp_uniform_growth
#print axioms physicalSchwartzTransport_uniform_prices
#print axioms physicalSchwartzUntransport_centered_uniform_prices
#print axioms physicalSchwartzRescaledSource_rectangle
#print axioms physicalSchwartzTransport_uniform_signed_prices
#print axioms physicalSchwartzTransport_uniform_scaled_prices


/-- The joint derivative estimate on a bounded parameter set retains
derivatives in the parameters themselves. -/
private theorem physicalSchwartz_joint_bounded_growth {Q V : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Q × X → V)
    (hf : f.HasTemperateGrowth) (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Q, ‖p‖ ≤ R →
      ∀ j ≤ N, ∀ x : X, ‖iteratedFDeriv ℝ j f (p,x)‖ ≤ C*(1+‖x‖)^l := by
  obtain ⟨l,A,hA,paid⟩ := hf.norm_iteratedFDeriv_le_uniform N
  refine ⟨l,A*(1+R)^l,by positivity,?_⟩
  intro p hp j hj x
  have prod : ‖(p,x)‖ ≤ R+‖x‖ := by
    rw [Prod.norm_def]
    exact max_le (hp.trans (le_add_of_nonneg_right (norm_nonneg x)))
      (le_add_of_nonneg_left hR)
  have grow : 1+‖(p,x)‖ ≤ (1+R)*(1+‖x‖) := by
    nlinarith only [prod,mul_nonneg hR (norm_nonneg x)]
  calc
    _ ≤ A*(1+‖(p,x)‖)^l := paid j hj (p,x)
    _ ≤ A*((1+R)*(1+‖x‖))^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) grow l) hA
    _ = (A*(1+R)^l)*(1+‖x‖)^l := by rw [mul_pow]; ring

/-- The whitening is allowed to vary in its actual ambient linear-map
space. Its inverse is only used to pay decay at the chosen point. -/
abbrev PhysicalTransportData (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  PhysicalChirpData X × (X →L[ℝ] X)

def jointPhysicalAffine (p : PhysicalTransportData X × X) : X :=
  p.1.2 (p.2-p.1.1.2.2.2)

def jointPhysicalPhase (p : PhysicalTransportData X × X) : ℂ :=
  jointPhysicalSchwartzChirp (p.1.1,p.2)

theorem jointPhysicalAffine_temperate :
    (jointPhysicalAffine (X := X)).HasTemperateGrowth := by
  let src := ContinuousLinearMap.fst ℝ (PhysicalTransportData X) X
  let arg := ContinuousLinearMap.snd ℝ (PhysicalTransportData X) X
  let whiten := (ContinuousLinearMap.snd ℝ (PhysicalChirpData X) (X →L[ℝ] X)).comp src
  let chirp := (ContinuousLinearMap.fst ℝ (PhysicalChirpData X) (X →L[ℝ] X)).comp src
  let tail := (ContinuousLinearMap.snd ℝ ℝ ((X →L[ℝ] ℝ) × (X →L[ℝ] X →L[ℝ] ℝ) × X)).comp chirp
  let pair := (ContinuousLinearMap.snd ℝ (X →L[ℝ] ℝ) ((X →L[ℝ] X →L[ℝ] ℝ) × X)).comp tail
  let center := (ContinuousLinearMap.snd ℝ (X →L[ℝ] X →L[ℝ] ℝ) X).comp pair
  exact (ContinuousLinearMap.id ℝ (X →L[ℝ] X)).bilinear_hasTemperateGrowth
    (projection_growth (PhysicalTransportData X × X) (X →L[ℝ] X) whiten)
    (difference_growth (PhysicalTransportData X × X) X arg center)

theorem jointPhysicalPhase_temperate :
    (jointPhysicalPhase (X := X)).HasTemperateGrowth := by
  let chirp := (ContinuousLinearMap.fst ℝ (PhysicalChirpData X) (X →L[ℝ] X)).comp
    (ContinuousLinearMap.fst ℝ (PhysicalTransportData X) X)
  let slice := chirp.prod (ContinuousLinearMap.snd ℝ (PhysicalTransportData X) X)
  exact (jointPhysicalSchwartzChirp_temperate (X := X)).comp
    (projection_growth (PhysicalTransportData X × X) (PhysicalChirpData X × X) slice)

/-- Simultaneous variation of the phase, centre and real coordinate map,
with the same original Schwartz amplitude. -/
def jointPhysicalSchwartzRestore (f : SchwartzMap X ℂ) (p : PhysicalTransportData X × X) : ℂ :=
  jointPhysicalPhase p * f (jointPhysicalAffine p)

theorem jointPhysicalSchwartzRestore_smooth (f : SchwartzMap X ℂ) :
    ContDiff ℝ ∞ (jointPhysicalSchwartzRestore f) :=
  (jointPhysicalPhase_temperate (X := X)).1.mul (f.smooth'.comp (jointPhysicalAffine_temperate (X := X)).1)

theorem jointPhysicalSchwartzRestore_apply (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X) (z x : X)
    (f : SchwartzMap X ℂ) :
    jointPhysicalSchwartzRestore f (((m,ξ,B,z),e.toContinuousLinearMap),x) =
      physicalSchwartzTransport m ξ B e z f x :=
  (physicalSchwartzTransport_apply m ξ B e z f x).symm


private abbrev jetNormOn (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) : Norm (U [×j]→L[ℝ] V) :=
  inferInstance

private theorem jetNormOn_nonneg (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : ℕ) (A : U [×j]→L[ℝ] V) :
    0 ≤ ‖A‖ :=
  norm_nonneg A

@[reducible] private local instance transportJetNorm (j : ℕ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Norm ((PhysicalTransportData X × X) [×j]→L[ℝ] V) :=
  jetNormOn (PhysicalTransportData X × X) V j

/-- The explicit numerical cost of the original joint transform, from
the joint growth estimates of its actual phase and affine map. -/
private theorem jointPhysicalSchwartzRestore_price_of_growth
    (R : ℝ) (hR : 1 ≤ R) (k n u v : ℕ) (A «D» : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ «D»)
    (phase : ∀ p : PhysicalTransportData X, ‖p‖ ≤ R → ∀ j ≤ n, ∀ x : X,
      ‖iteratedFDeriv ℝ j jointPhysicalPhase (p,x)‖ ≤ A*(1+‖x‖)^u)
    (affine : ∀ p : PhysicalTransportData X, ‖p‖ ≤ R → ∀ j ≤ n, ∀ x : X,
      ‖iteratedFDeriv ℝ j jointPhysicalAffine (p,x)‖ ≤ «D»*(1+‖x‖)^v) :
    let q := k+u+v*n
    let K : ℝ := (n.choose (n/2):ℝ)*A*(n.factorial:ℝ)*(«D»+1)^n*2^q
    let H := K*(1+R)^q
    ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
      (e : X ≃L[ℝ] X) (z : X),
      ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
      ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (f : SchwartzMap X ℂ) (x : X),
      (1+‖x‖)^k *
        ‖iteratedFDeriv ℝ n (jointPhysicalSchwartzRestore f)
          (((m,ξ,B,z),e.toContinuousLinearMap),x)‖ ≤
        (((n:ℝ)+1)*H)*((Finset.Iic (q,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  intro q K H
  have hRp : 0 ≤ R := zero_le_one.trans hR
  intro m ξ B e z hdata he hei f x
  let p : PhysicalTransportData X := ((m,ξ,B,z),e.toContinuousLinearMap)
  have hp : ‖p‖ ≤ R := by
    change max ‖(m,ξ,B,z)‖ ‖e.toContinuousLinearMap‖ ≤ R
    exact max_le hdata he
  have hz : ‖z‖ ≤ R := by
    simp only [Prod.norm_def] at hdata
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hdata))
  let y := e (x-z)
  let Q := ((Finset.Iic (q,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have den : 0 < (1+‖y‖)^q := by positivity
  let F := 2^q*Q/(1+‖y‖)^q
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have point (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f y‖ ≤ F := by
    apply (le_div_iff₀' den).mpr
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (q,n)) (k := q) (n := i) le_rfl hi f y
  let J := («D»+1)*(1+‖x‖)^v
  have hJ : 1 ≤ J := by
    have first : 1 ≤ «D»+1 := by linarith
    have second : 1 ≤ (1+‖x‖)^v := one_le_pow₀ (by simp)
    simpa only [one_mul] using
      mul_le_mul first second zero_le_one (zero_le_one.trans first)
  have derivative (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (f ∘ jointPhysicalAffine) (p,x)‖ ≤
        (n.factorial:ℝ)*F*J^n := by
    have inner (i : ℕ) (hip : 1 ≤ i) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i jointPhysicalAffine (p,x)‖ ≤ J^i := by
      calc
        _ ≤ «D»*(1+‖x‖)^v := affine p hp i (hi.trans hj) x
        _ ≤ («D»+1)*(1+‖x‖)^v :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        _ ≤ J^i := le_self_pow₀ hJ (by omega)
    have outer (i : ℕ) (hi : i ≤ j) :
        ‖iteratedFDeriv ℝ i f (jointPhysicalAffine (p,x))‖ ≤ F :=
      point i (hi.trans hj)
    have comp := norm_iteratedFDeriv_comp_le f.smooth' (jointPhysicalAffine_temperate (X := X)).1
      (n := j) (by simp) (p,x) outer inner
    have fact : (j.factorial:ℝ) ≤ (n.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le hj
    exact comp.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right fact hF)
      (pow_le_pow_right₀ hJ hj) (pow_nonneg (zero_le_one.trans hJ) _)
      (mul_nonneg (Nat.cast_nonneg _) hF))
  have weight : (1+‖x‖)^q/(1+‖y‖)^q ≤ (1+R)^q := by
    apply (div_le_iff₀ den).mpr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (physicalSchwartz_affine_weight R hRp e z x hei hz) q
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have term (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      (1+‖x‖)^k *
        ((n.choose i:ℝ)*‖iteratedFDeriv ℝ i jointPhysicalPhase (p,x)‖*
          ‖iteratedFDeriv ℝ (n-i) (f ∘ jointPhysicalAffine) (p,x)‖) ≤ H*Q := by
    have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
    have hchoose : (n.choose i:ℝ) ≤ (n.choose (n/2):ℝ) := by
      exact_mod_cast i.choose_le_middle n
    have hp := phase p hp i hin x
    have hd := derivative (n-i) (Nat.sub_le n i)
    have power : (1+‖x‖)^q = (1+‖x‖)^k*(1+‖x‖)^u*((1+‖x‖)^v)^n := by
      simp only [q,pow_add,pow_mul,mul_assoc]
    calc
      _ ≤ (1+‖x‖)^k*((n.choose (n/2):ℝ)*(A*(1+‖x‖)^u)*
          ((n.factorial:ℝ)*F*J^n)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul hchoose hp
            (jetNormOn_nonneg (PhysicalTransportData X × X) ℂ i
              (iteratedFDeriv ℝ i jointPhysicalPhase (p,x))) (Nat.cast_nonneg _)) hd
          (jetNormOn_nonneg (PhysicalTransportData X × X) ℂ (n-i)
            (iteratedFDeriv ℝ (n-i) (f ∘ jointPhysicalAffine) (p,x)))
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA (by positivity)))) (by positivity)
      _ = K*((1+‖x‖)^q/(1+‖y‖)^q)*Q := by
        rw [power]
        dsimp only [K,F,J]
        rw [mul_pow]
        ring
      _ ≤ K*(1+R)^q*Q := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left weight hK) hQ
      _ = H*Q := rfl
  change (1+‖x‖)^k *
    ‖iteratedFDeriv ℝ n (fun t : PhysicalTransportData X × X =>
      jointPhysicalPhase t*(f ∘ jointPhysicalAffine) t) (p,x)‖ ≤ ((n:ℝ)+1)*H*Q
  calc
    _ ≤ (1+‖x‖)^k*∑ i ∈ Finset.range (n+1),
        (n.choose i:ℝ)*‖iteratedFDeriv ℝ i jointPhysicalPhase (p,x)‖*
          ‖iteratedFDeriv ℝ (n-i) (f ∘ jointPhysicalAffine) (p,x)‖ :=
      mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_le (jointPhysicalPhase_temperate (X := X)).1
          (f.smooth'.comp (jointPhysicalAffine_temperate (X := X)).1) (p,x) (n := n) (by simp))
        (by positivity)
    _ = ∑ i ∈ Finset.range (n+1), (1+‖x‖)^k*
        ((n.choose i:ℝ)*‖iteratedFDeriv ℝ i jointPhysicalPhase (p,x)‖*
          ‖iteratedFDeriv ℝ (n-i) (f ∘ jointPhysicalAffine) (p,x)‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), H*Q := Finset.sum_le_sum term
    _ = ((n:ℝ)+1)*H*Q := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring


private theorem physicalSchwartz_joint_growth_bound {Q V : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Q × X → V)
    (N l : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (paid : ∀ j ≤ N, ∀ t, ‖iteratedFDeriv ℝ j f t‖ ≤ A*(1+‖t‖)^l)
    (R : ℝ) (hR : 0 ≤ R) (p : Q) (hp : ‖p‖ ≤ R) (j : ℕ) (hj : j ≤ N) (x : X) :
    ‖iteratedFDeriv ℝ j f (p,x)‖ ≤ (A*(1+R)^l)*(1+‖x‖)^l := by
  have prod : ‖(p,x)‖ ≤ R+‖x‖ := by
    rw [Prod.norm_def]
    exact max_le (hp.trans (le_add_of_nonneg_right (norm_nonneg x)))
      (le_add_of_nonneg_left hR)
  have grow : 1+‖(p,x)‖ ≤ (1+R)*(1+‖x‖) := by
    nlinarith only [prod,mul_nonneg hR (norm_nonneg x)]
  calc
    _ ≤ A*(1+‖(p,x)‖)^l := paid j hj (p,x)
    _ ≤ A*((1+R)*(1+‖x‖))^l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) grow l) hA
    _ = _ := by rw [mul_pow]; ring

/-- The exponent and coefficient are chosen before the parameter radius.
Thus a later radius with a proved scale loss contributes only its
explicit power, rather than an unspecified late constant. -/
theorem jointPhysicalSchwartzRestore_polynomial_prices (k n : ℕ) :
    ∃ q p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        ∀ (f : SchwartzMap X ℂ) (x : X),
        (1+‖x‖)^k *
          ‖iteratedFDeriv ℝ n (jointPhysicalSchwartzRestore f)
            (((m,ξ,B,z),e.toContinuousLinearMap),x)‖ ≤
          (C*R^p)*((Finset.Iic (q,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨u,A,hA,phase⟩ := (jointPhysicalPhase_temperate (X := X)).norm_iteratedFDeriv_le_uniform n
  obtain ⟨v,«D»,hD,affine⟩ := (jointPhysicalAffine_temperate (X := X)).norm_iteratedFDeriv_le_uniform n
  let q := k+u+v*n
  let power := u+v*n+q
  let base : ℝ := ((n:ℝ)+1)*(n.choose (n/2):ℝ)*A*(n.factorial:ℝ)*(«D»+1)^n*2^q
  have hb : 0 ≤ base := by dsimp only [base]; positivity
  refine ⟨q,power,(base+1)*2^power,by positivity,?_⟩
  intro R hR m ξ B e z hp he hei f x
  have hRp : 0 ≤ R := zero_le_one.trans hR
  have phaseR := physicalSchwartz_joint_growth_bound
    (jointPhysicalPhase (X := X)) n u A hA phase R hRp
  have affineR := physicalSchwartz_joint_growth_bound
    (jointPhysicalAffine (X := X)) n v «D» hD affine R hRp
  have paid := jointPhysicalSchwartzRestore_price_of_growth R hR k n u v
    (A*(1+R)^u) («D»*(1+R)^v) (by positivity) (by positivity) phaseR affineR
    m ξ B e z hp he hei f x
  let fee : ℝ := ((n:ℝ)+1)*((n.choose (n/2):ℝ)*(A*(1+R)^u)*
    (n.factorial:ℝ)*(«D»*(1+R)^v+1)^n*2^q*(1+R)^q)
  have estimate : fee ≤ ((base+1)*2^power)*R^power := by
    have unit : 1 ≤ (1+R)^v := one_le_pow₀ (by linarith)
    have inflate : «D»*(1+R)^v+1 ≤ («D»+1)*(1+R)^v := by nlinarith only [unit]
    have powerEq : (1+R)^power = (1+R)^u*((1+R)^v)^n*(1+R)^q := by
      simp only [power,pow_add,pow_mul,mul_assoc]
    have reduced : fee ≤ base*(1+R)^power := by
      calc
        _ ≤ ((n:ℝ)+1)*((n.choose (n/2):ℝ)*(A*(1+R)^u)*
            (n.factorial:ℝ)*((«D»+1)*(1+R)^v)^n*2^q*(1+R)^q) := by
          dsimp only [fee]
          gcongr
        _ = base*(1+R)^power := by
          rw [powerEq,mul_pow]
          dsimp only [base]
          ring
    have radius : (1+R)^power ≤ 2^power*R^power := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      fee ≤ base*(1+R)^power := reduced
      _ ≤ (base+1)*(2^power*R^power) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) radius (by positivity) (by positivity)
      _ = ((base+1)*2^power)*R^power := by ring
  exact paid.trans (mul_le_mul_of_nonneg_right estimate (apply_nonneg _ _))

/-- All mixed derivatives have a uniform finite Schwartz budget on any
prescribed bounded set of the actual physical data. -/
theorem jointPhysicalSchwartzRestore_uniform_prices (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        ∀ (f : SchwartzMap X ℂ) (x : X),
        (1+‖x‖)^k *
          ‖iteratedFDeriv ℝ n (jointPhysicalSchwartzRestore f)
            (((m,ξ,B,z),e.toContinuousLinearMap),x)‖ ≤
          C*((Finset.Iic (q,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨q,p,C,hC,paid⟩ := jointPhysicalSchwartzRestore_polynomial_prices (X := X) k n
  refine ⟨q,C*R^p,mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hR) p),?_⟩
  exact paid R hR

#print axioms jointPhysicalSchwartzRestore_polynomial_prices

#print axioms jointPhysicalAffine_temperate
#print axioms jointPhysicalPhase_temperate
#print axioms jointPhysicalSchwartzRestore_smooth
#print axioms jointPhysicalSchwartzRestore_uniform_prices


/-- Enlarging the finite weight/derivative rectangle only increases its
Schwartz seminorm. This is the rectangle used by every later datum. -/
private theorem physicalSchwartz_rectangle_mono {q q' n n' : ℕ}
    (hq : q ≤ q') (hn : n ≤ n') (f : SchwartzMap X ℂ) :
    ((Finset.Iic (q,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f ≤
      ((Finset.Iic (q',n')).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  have sub : Finset.Iic (q,n) ⊆ Finset.Iic (q',n') := by
    intro a ha
    have h := Finset.mem_Iic.mp ha
    exact Finset.mem_Iic.mpr ⟨h.1.trans hq,h.2.trans hn⟩
  exact Seminorm.le_def.1 (Finset.sup_mono sub) f

section RescaledSourceLp
open MeasureTheory
variable {dimension : ℕ}
local notation "Model" => EuclideanSpace ℝ (Fin dimension)

/-- Price a fixed Schwartz operator on the unwhitened forcing in physical
`L²`. The support radius, Hermite width and source jet width are measured
separately. The operator and the coordinate bound precede the source. -/
theorem physicalSchwartzUntransport_rescaledSource_L2_price
    (T : SchwartzMap Model ℂ →L[ℝ] SchwartzMap Model ℂ) (R : ℝ) (hR : 1 ≤ R) :
    ∃ K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : Model →L[ℝ] ℝ) (B : Model →L[ℝ] Model →L[ℝ] ℝ)
        (e : Model ≃L[ℝ] Model), ‖(m,ξ,B,(0 : Model))‖ ≤ R →
        ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
      ∀ (c : Model) (d δ b : ℝ), 0 < d → 0 < δ →
      ∀ (source : Model → ℂ) (f : SchwartzMap Model ℂ), (∀ y, f y = source (c+d • y)) →
        tsupport source ⊆ Metric.closedBall c b → ∀ M : ℝ, 0 ≤ M →
        (∀ j ≤ N, ∀ x ∈ tsupport source, δ^j*‖iteratedFDeriv ℝ j source x‖ ≤ M) →
        ‖(T (physicalSchwartzUntransport m ξ B e 0 f)).toLp 2 (volume : Measure Model)‖ ≤
          C*(max 1 (b/d))^K*(max 1 (d/δ))^N*M := by
  classical
  let p := schwartzSeminormFamily ℝ Model ℂ
  obtain ⟨k,A,hA,lp⟩ := SchwartzMap.norm_toLp_le_seminorm (E := Model) ℝ ℂ 2 volume
  let out : Finset (ℕ × ℕ) := Finset.Iic (k,0)
  choose inputs fee _hne operatorPrice using
    fun i : ℕ × ℕ => physicalSchwartz_finite_seminorm_price T i.1 i.2
  let slots := out.biUnion inputs
  let opFee := ∑ i ∈ out, (fee i : ℝ)
  have ho : 0 ≤ opFee := Finset.sum_nonneg fun i _ => (fee i).property
  have onOperator (v : SchwartzMap Model ℂ) : (out.sup p) (T v) ≤ opFee*(slots.sup p) v := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg ho (apply_nonneg _ _))
    intro i hi
    have subset : inputs i ⊆ slots := fun a ha => Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
    have unit : (fee i : ℝ) ≤ opFee := Finset.single_le_sum (fun j _ => (fee j).property) hi
    have bound : p i (T v) ≤ (fee i : ℝ)*((inputs i).sup p) v := operatorPrice i v
    exact bound.trans (mul_le_mul unit (Seminorm.le_def.1 (Finset.sup_mono subset) v)
      (apply_nonneg _ _) ho)
  choose loss cost hc inversePrice using fun i : ℕ × ℕ =>
    physicalSchwartzUntransport_centered_uniform_prices (X := Model) R hR i.1 i.2
  let K := slots.sup (fun i => loss i+i.1)
  let N := slots.sup Prod.snd
  let invFee := ∑ i ∈ slots, cost i
  have hiFee : 0 ≤ invFee := Finset.sum_nonneg fun i _ => hc i
  refine ⟨K,N,A*opFee*invFee,mul_nonneg (mul_nonneg hA ho) hiFee,?_⟩
  intro m ξ B e hp he hei c d δ b hd hδ source f read support M hM jets
  let v := physicalSchwartzUntransport m ξ B e 0 f
  let Q := ((Finset.Iic (K,N)).sup p) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have onInverse : (slots.sup p) v ≤ invFee*Q := by
    apply Seminorm.finset_sup_apply_le (mul_nonneg hiFee hQ)
    intro i hi
    have weight : loss i+i.1 ≤ K := Finset.le_sup (f := fun i => loss i+i.1) hi
    have order : i.2 ≤ N := Finset.le_sup hi
    exact (inversePrice i m ξ B e hp he hei f).trans (mul_le_mul
      (Finset.single_le_sum (fun j _ => hc j) hi) (physicalSchwartz_rectangle_mono weight order f)
      (apply_nonneg _ _) hiFee)
  have ratio : 1 ≤ max 1 (d/δ) := le_max_left _ _
  have sourcePrice : Q ≤ (max 1 (b/d))^K*((max 1 (d/δ))^N*M) := by
    apply physicalSchwartzRescaledSource_rectangle K N c d b hd source f read support _
      (mul_nonneg (pow_nonneg (zero_le_one.trans ratio) _) hM)
    intro j hj x hx
    have scale : (d/δ)^j ≤ (max 1 (d/δ))^N :=
      (pow_le_pow_left₀ (div_nonneg hd.le hδ.le) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ ratio hj)
    calc
      _ = (d/δ)^j*(δ^j*‖iteratedFDeriv ℝ j source x‖) := by
        rw [← mul_assoc,← mul_pow,div_mul_cancel₀ d hδ.ne']
      _ ≤ _ := mul_le_mul scale (jets j hj x hx)
        (mul_nonneg (pow_nonneg hδ.le _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans ratio) _)
  calc
    _ ≤ A*(out.sup p) (T v) := lp (T v)
    _ ≤ A*(opFee*(invFee*((max 1 (b/d))^K*((max 1 (d/δ))^N*M)))) :=
      mul_le_mul_of_nonneg_left ((onOperator v).trans (mul_le_mul_of_nonneg_left
        (onInverse.trans (mul_le_mul_of_nonneg_left sourcePrice hiFee)) ho)) hA
    _ = _ := by ring

end RescaledSourceLp

#print axioms physicalSchwartzUntransport_rescaledSource_L2_price

/-- One rectangle and one polynomial radius price cover every derivative
up to the chosen order. The choices precede the radius and all physical
data, so no derivative order selects a new whitening or amplitude. -/
theorem jointPhysicalSchwartzRestore_polynomial_jet_prices (k N : ℕ) :
    ∃ q p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        ∀ j ≤ N, ∀ (f : SchwartzMap X ℂ) (x : X),
        (1+‖x‖)^k *
          ‖iteratedFDeriv ℝ j (jointPhysicalSchwartzRestore f)
            (((m,ξ,B,z),e.toContinuousLinearMap),x)‖ ≤
          (C*R^p)*((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  classical
  choose q p C hC price using fun j : Fin (N+1) =>
    jointPhysicalSchwartzRestore_polynomial_prices (X := X) k j.val
  let q₀ := Finset.univ.sup q
  let p₀ := Finset.univ.sup p
  let fee : ℝ := 1+∑ i, C i
  have positive : 0 < fee := by
    dsimp only [fee]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hC i).le)
  refine ⟨q₀,p₀,fee,positive,?_⟩
  intro R hR m ξ B e z hm he hei j hj f x
  let i : Fin (N+1) := ⟨j,by omega⟩
  have hq : q i ≤ q₀ := Finset.le_sup (Finset.mem_univ i)
  have hp : p i ≤ p₀ := Finset.le_sup (Finset.mem_univ i)
  have hc : C i ≤ fee :=
    (Finset.single_le_sum (fun b _ => (hC b).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpow : R^(p i) ≤ R^p₀ := pow_le_pow_right₀ hR hp
  have hfee : C i*R^(p i) ≤ fee*R^p₀ :=
    mul_le_mul hc hpow (pow_nonneg (zero_le_one.trans hR) _) positive.le
  have hrect := physicalSchwartz_rectangle_mono hq hj f
  exact (price i R hR m ξ B e z hm he hei f x).trans
    (mul_le_mul hfee hrect (apply_nonneg _ _)
      (mul_nonneg positive.le (pow_nonneg (zero_le_one.trans hR) _)))

section MovingPhysicalData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pull back the actual joint transform along one smooth physical
parameter map. The inner derivative fee is explicit, and the inverse
coordinate bound is needed only at the point under observation. -/
theorem jointPhysicalSchwartzRestore_pullback_prices (k N : ℕ) :
    ∃ q p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R J : ℝ, 1 ≤ R → 1 ≤ J →
      ∀ (a : V → PhysicalTransportData X × X), ContDiff ℝ ∞ a →
      ∀ (t : V) (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z x : X),
        a t = (((m,ξ,B,z),e.toContinuousLinearMap),x) →
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i a t‖ ≤ J^i) →
        ∀ j ≤ N, ∀ f : SchwartzMap X ℂ,
        (1+‖x‖)^k *
          ‖iteratedFDeriv ℝ j (jointPhysicalSchwartzRestore f ∘ a) t‖ ≤
          (C*R^p*J^j)*((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨q,p,A,hA,price⟩ :=
    jointPhysicalSchwartzRestore_polynomial_jet_prices (X := X) k N
  have factpos : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos N
  refine ⟨q,p,(N.factorial:ℝ)*A,mul_pos factpos hA,?_⟩
  intro R J hR hJ a smooth t m ξ B e z x same hm he hei inner j hj f
  let Q := ((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  let w : ℝ := (1+‖x‖)^k
  have hw : 0 < w := by dsimp only [w]; positivity
  have hQ : 0 ≤ Q := apply_nonneg _ _
  have outer (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (jointPhysicalSchwartzRestore f) (a t)‖ ≤
        (A*R^p*Q)/w := by
    apply (le_div_iff₀' hw).mpr
    rw [same]
    exact price R hR m ξ B e z hm he hei i (hi.trans hj) f x
  have composed := norm_iteratedFDeriv_comp_le
    (jointPhysicalSchwartzRestore_smooth f) smooth (n := j) (by simp) t outer
      (fun i hi hin => inner i hi (hin.trans hj))
  have fact : (j.factorial:ℝ) ≤ (N.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  calc
    _ ≤ w*((j.factorial:ℝ)*((A*R^p*Q)/w)*J^j) :=
      mul_le_mul_of_nonneg_left composed hw.le
    _ = ((j.factorial:ℝ)*A*R^p*J^j)*Q := by
      field_simp [hw.ne']
      <;> ring
    _ ≤ ((N.factorial:ℝ)*A*R^p*J^j)*Q := by
      gcongr
    _ = _ := rfl

/-- The original frequency, quadratic phase, centre and whitening are
encoded without a coordinate or frame replacement. -/
def physicalTransportFamilyCoordinates
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) : V → PhysicalTransportData X × X :=
  fun t => (((m t,ξ t,B t,z t),(e t).toContinuousLinearMap),x t)

theorem physicalTransportFamilyCoordinates_smooth
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X)
    (hm : ContDiff ℝ ∞ m) (hξ : ContDiff ℝ ∞ ξ) (hB : ContDiff ℝ ∞ B)
    (he : ContDiff ℝ ∞ (fun t => (e t).toContinuousLinearMap))
    (hz : ContDiff ℝ ∞ z) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (physicalTransportFamilyCoordinates m ξ B e z x) :=
  (((hm.prodMk (hξ.prodMk (hB.prodMk hz))).prodMk he).prodMk hx)

/-- Evaluate the same transported amplitude along its physical data
family. Differentiation of this value includes every parameter. -/
def movingPhysicalSchwartzValue
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ) : V → ℂ :=
  fun t => physicalSchwartzTransport (m t) (ξ t) (B t) (e t) (z t) f (x t)

theorem movingPhysicalSchwartzValue_eq
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ) :
    movingPhysicalSchwartzValue m ξ B e z x f =
      jointPhysicalSchwartzRestore f ∘ physicalTransportFamilyCoordinates m ξ B e z x := by
  funext t
  exact (jointPhysicalSchwartzRestore_apply (m t) (ξ t) (B t) (e t) (z t) (x t) f).symm

theorem movingPhysicalSchwartzValue_smooth
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ)
    (smooth : ContDiff ℝ ∞ (physicalTransportFamilyCoordinates m ξ B e z x)) :
    ContDiff ℝ ∞ (movingPhysicalSchwartzValue m ξ B e z x f) := by
  rw [movingPhysicalSchwartzValue_eq]
  exact (jointPhysicalSchwartzRestore_smooth f).comp smooth

/-- A finite spatial and parameter jet budget for the true moving data.
The radius exponent and coefficient precede both the data family and
its derivative fee. -/
theorem movingPhysicalSchwartzValue_prices (k N : ℕ) :
    ∃ q p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R J : ℝ, 1 ≤ R → 1 ≤ J →
      ∀ (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
        (e : V → X ≃L[ℝ] X) (z x : V → X),
        ContDiff ℝ ∞ (physicalTransportFamilyCoordinates m ξ B e z x) →
        ∀ t : V, ‖(m t,ξ t,B t,z t)‖ ≤ R →
          ‖(e t).toContinuousLinearMap‖ ≤ R →
          ‖(e t).symm.toContinuousLinearMap‖ ≤ R →
          (∀ i, 1 ≤ i → i ≤ N →
            ‖iteratedFDeriv ℝ i (physicalTransportFamilyCoordinates m ξ B e z x) t‖ ≤ J^i) →
          ∀ j ≤ N, ∀ f : SchwartzMap X ℂ,
          (1+‖x t‖)^k *
            ‖iteratedFDeriv ℝ j (movingPhysicalSchwartzValue m ξ B e z x f) t‖ ≤
            (C*R^p*J^j)*((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨q,p,C,hC,price⟩ :=
    jointPhysicalSchwartzRestore_pullback_prices (X := X) (V := V) k N
  refine ⟨q,p,C,hC,?_⟩
  intro R J hR hJ m ξ B e z x smooth t hm he hei inner j hj f
  rw [movingPhysicalSchwartzValue_eq]
  exact price R J hR hJ (physicalTransportFamilyCoordinates m ξ B e z x)
    smooth t (m t) (ξ t) (B t) (e t) (z t) (x t) rfl hm he hei inner j hj f

/-- The negative harmonic is conjugation of the same moving solution,
including derivatives of its genuine physical parameters. -/
theorem movingPhysicalSchwartzValue_negative
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ) :
    movingPhysicalSchwartzValue (fun t => -m t) ξ B e z x (physicalSchwartzConjugate f) =
      Complex.conjCLE.toContinuousLinearMap ∘ movingPhysicalSchwartzValue m ξ B e z x f := by
  funext t
  exact (congrArg (fun g : SchwartzMap X ℂ => g (x t))
    (physicalSchwartzConjugate_transport (m t) (ξ t) (B t) (e t) (z t) f)).symm

theorem movingPhysicalSchwartzValue_negative_jet_le
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ)
    (smooth : ContDiff ℝ ∞ (physicalTransportFamilyCoordinates m ξ B e z x))
    (j : ℕ) (t : V) :
    ‖iteratedFDeriv ℝ j
      (movingPhysicalSchwartzValue (fun s => -m s) ξ B e z x (physicalSchwartzConjugate f)) t‖ ≤
      ‖iteratedFDeriv ℝ j (movingPhysicalSchwartzValue m ξ B e z x f) t‖ := by
  rw [movingPhysicalSchwartzValue_negative]
  have hL : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ (1:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp
  have price := Complex.conjCLE.toContinuousLinearMap.norm_iteratedFDeriv_comp_left (x := t)
    (movingPhysicalSchwartzValue_smooth m ξ B e z x f smooth).contDiffAt
      (n := j) (by simp)
  exact price.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL
      (norm_nonneg (iteratedFDeriv ℝ j (movingPhysicalSchwartzValue m ξ B e z x f) t)))

/-- Realification has the explicit factor two at every derivative order. -/
theorem movingPhysicalRealSchwartzWave_jet_le
    (m : V → ℝ) (ξ : V → X →L[ℝ] ℝ) (B : V → X →L[ℝ] X →L[ℝ] ℝ)
    (e : V → X ≃L[ℝ] X) (z x : V → X) (f : SchwartzMap X ℂ)
    (smooth : ContDiff ℝ ∞ (physicalTransportFamilyCoordinates m ξ B e z x))
    (j : ℕ) (t : V) :
    ‖iteratedFDeriv ℝ j
      (fun s => physicalRealSchwartzWave (m s) (ξ s) (B s) (e s) (z s) f (x s)) t‖ ≤
      2*‖iteratedFDeriv ℝ j (movingPhysicalSchwartzValue m ξ B e z x f) t‖ := by
  let L : ℂ →L[ℝ] ℝ := (2:ℝ) • Complex.reCLM
  have hL : ‖L‖ ≤ (2:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro u
    change ‖(2:ℝ)*u.re‖ ≤ 2*‖u‖
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm u) (by norm_num)
  change ‖iteratedFDeriv ℝ j
    (L ∘ movingPhysicalSchwartzValue m ξ B e z x f) t‖ ≤ _
  exact (L.norm_iteratedFDeriv_comp_left
    (movingPhysicalSchwartzValue_smooth m ξ B e z x f smooth).contDiffAt (n := j) (by simp)).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- A finite family of fixed Schwartz profiles may have genuinely varying
scalar coefficients. The binomial factor pays the actual Leibniz rule;
the right-hand side records the sum of the original profile seminorms. -/
theorem jointPhysicalSchwartzRestore_finite_family_prices
    {κ : Type*} [Fintype κ] (k N : ℕ) :
    ∃ q p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ R J A : ℝ, 1 ≤ R → 1 ≤ J → 0 ≤ A →
      ∀ (a : V → PhysicalTransportData X × X), ContDiff ℝ ∞ a →
      ∀ (t : V) (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z x : X),
        a t = (((m,ξ,B,z),e.toContinuousLinearMap),x) →
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R →
        (∀ i, 1 ≤ i → i ≤ N → ‖iteratedFDeriv ℝ i a t‖ ≤ J^i) →
        ∀ (c : κ → V → ℂ), (∀ i, ContDiff ℝ ∞ (c i)) →
        (∀ i j, j ≤ N → ‖iteratedFDeriv ℝ j (c i) t‖ ≤ A*J^j) →
        ∀ f : κ → SchwartzMap X ℂ,
        (1+‖x‖)^k *
          ‖iteratedFDeriv ℝ N (fun s => ∑ i, c i s*jointPhysicalSchwartzRestore (f i) (a s)) t‖ ≤
          (C*A*R^p*J^N)*
            ∑ i, ((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) (f i) := by
  classical
  obtain ⟨q,p,C,hC,price⟩ :=
    jointPhysicalSchwartzRestore_pullback_prices (X := X) (V := V) k N
  refine ⟨q,p,2^N*C,mul_pos (by positivity) hC,?_⟩
  intro R J A hR hJ hA a smooth t m ξ B e z x same hm he hei inner c hc coef f
  let Q (i : κ) := ((Finset.Iic (q,N)).sup (schwartzSeminormFamily ℝ X ℂ)) (f i)
  let w : ℝ := (1+‖x‖)^k
  let F (i : κ) : V → ℂ := jointPhysicalSchwartzRestore (f i) ∘ a
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hQ (i : κ) : 0 ≤ Q i := apply_nonneg _ _
  have hF (i : κ) : ContDiff ℝ ∞ (F i) :=
    (jointPhysicalSchwartzRestore_smooth (f i)).comp smooth
  have lower (i : κ) (j : ℕ) (hj : j ≤ N) :
      w*‖iteratedFDeriv ℝ j (F i) t‖ ≤ (C*R^p*J^j)*Q i :=
    price R J hR hJ a smooth t m ξ B e z x same hm he hei inner j hj (f i)
  have piece (i : κ) :
      w*‖iteratedFDeriv ℝ N (fun s => c i s*F i s) t‖ ≤
        (2^N*C*A*R^p*J^N)*Q i := by
    have term (j : ℕ) (hj : j ∈ Finset.range (N+1)) :
        w*((N.choose j:ℝ)*‖iteratedFDeriv ℝ j (c i) t‖*
          ‖iteratedFDeriv ℝ (N-j) (F i) t‖) ≤
        (N.choose j:ℝ)*(A*C*R^p*J^N*Q i) := by
      have hjn : j ≤ N := Finset.mem_range_succ_iff.mp hj
      have add : j+(N-j) = N := Nat.add_sub_of_le hjn
      calc
        _ = (N.choose j:ℝ)*‖iteratedFDeriv ℝ j (c i) t‖*
            (w*‖iteratedFDeriv ℝ (N-j) (F i) t‖) := by ring
        _ ≤ (N.choose j:ℝ)*(A*J^j)*((C*R^p*J^(N-j))*Q i) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (coef i j hjn) (Nat.cast_nonneg _))
            (lower i (N-j) (Nat.sub_le N j)) (mul_nonneg hw (norm_nonneg _)) (by positivity)
        _ = (N.choose j:ℝ)*(A*C*R^p*(J^j*J^(N-j))*Q i) := by ring
        _ = _ := by rw [← pow_add,add]
    have binomial : (∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)) = 2^N := by
      exact_mod_cast Nat.sum_range_choose N
    calc
      _ ≤ w*∑ j ∈ Finset.range (N+1),
          (N.choose j:ℝ)*‖iteratedFDeriv ℝ j (c i) t‖*
            ‖iteratedFDeriv ℝ (N-j) (F i) t‖ :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (hc i) (hF i) t (by simp)) hw
      _ = ∑ j ∈ Finset.range (N+1),
          w*((N.choose j:ℝ)*‖iteratedFDeriv ℝ j (c i) t‖*
            ‖iteratedFDeriv ℝ (N-j) (F i) t‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range (N+1), (N.choose j:ℝ)*(A*C*R^p*J^N*Q i) :=
        Finset.sum_le_sum term
      _ = (2^N*C*A*R^p*J^N)*Q i := by
        rw [← Finset.sum_mul,binomial]
        ring
  have derivative :
      iteratedFDeriv ℝ N (fun s => ∑ i, c i s*F i s) t =
        ∑ i, iteratedFDeriv ℝ N (fun s => c i s*F i s) t :=
    iteratedFDeriv_fun_sum_apply fun i _ =>
      ((hc i).mul (hF i)).contDiffAt.of_le (by simp)
  change w*‖iteratedFDeriv ℝ N (fun s => ∑ i, c i s*F i s) t‖ ≤ _
  rw [derivative]
  calc
    _ ≤ w*∑ i, ‖iteratedFDeriv ℝ N (fun s => c i s*F i s) t‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ = ∑ i, w*‖iteratedFDeriv ℝ N (fun s => c i s*F i s) t‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (2^N*C*A*R^p*J^N)*Q i := Finset.sum_le_sum fun i _ => piece i
    _ = _ := by rw [Finset.mul_sum]

end MovingPhysicalData

#print axioms jointPhysicalSchwartzRestore_polynomial_jet_prices
#print axioms jointPhysicalSchwartzRestore_pullback_prices
#print axioms movingPhysicalSchwartzValue_prices
#print axioms movingPhysicalSchwartzValue_negative_jet_le
#print axioms movingPhysicalRealSchwartzWave_jet_le
#print axioms jointPhysicalSchwartzRestore_finite_family_prices

end PhysicalSchwartzCoordinates

open CriticalEmbedding.Phase1 in
/-- Transfer the Hermite strain equation from the center kernel to the moving
metric kernel. The complementary component is evaluated on the row variation.
The Hermite error is defined and priced on the center kernel itself. -/
theorem physicalHermite_projected_strain_residual
    {S Q F : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < metric v v)
    (B B₀ : S →L[ℝ] Q) (onto : Function.Surjective B)
    (R₀ : Q →L[ℝ] S) (right : Function.RightInverse R₀ B₀)
    (T W : S →L[ℝ] F) (err : B₀.ker →L[ℝ] F) :
    let P := metricKernelProjection metric B
    let P₀ := (ContinuousLinearMap.id ℝ S - R₀.comp B₀).codRestrict B₀.ker (fun v => by
      change B₀ (v - R₀ (B₀ v)) = 0
      rw [map_sub, right (B₀ v), sub_self])
    (∀ k : B₀.ker, T k.val = W (P k.val) + err k) → ∀ t : S,
      W (P t) - T (P t) =
        (W.comp P - T) (R₀ ((B₀ - B) (P t))) - err (P₀ (P t)) ∧
      ‖W (P t) - T (P t)‖ ≤
        (‖(W.comp P - T).comp R₀‖ * ‖B - B₀‖ + ‖err‖ * ‖P₀‖) * ‖P‖ * ‖t‖ := by
  intro P P₀ row t
  let u := P t
  let d := R₀ ((B₀ - B) u)
  let N := W.comp P - T
  have hu : u ∈ B.ker := metricKernelProjection_mem metric positive B onto t
  have fixed : P u = u := metricKernelProjection_of_mem metric B u hu
  have delta : (B₀ - B) u = B₀ u := by
    change B₀ u - B u = B₀ u
    rw [show B u = 0 from hu, sub_zero]
  have split : (P₀ u).val + d = u := by
    change u - R₀ (B₀ u) + R₀ ((B₀ - B) u) = u
    rw [delta, sub_add_cancel]
  have center : N (P₀ u).val = -err (P₀ u) := by
    change W (P (P₀ u).val) - T (P₀ u).val = _
    rw [row (P₀ u)]
    abel
  have residual : W u - T u = N d - err (P₀ u) := by
    calc
      W u - T u = N u := by change _ = W (P u) - T u; rw [fixed]
      _ = N (P₀ u).val + N d := (congrArg N split.symm).trans (N.map_add _ _)
      _ = N d - err (P₀ u) := by rw [center]; abel
  refine ⟨residual, ?_⟩
  have rowPrice : ‖(B₀ - B) u‖ ≤ ‖B - B₀‖ * ‖u‖ := by
    calc
      _ ≤ ‖B₀ - B‖ * ‖u‖ := (B₀ - B).le_opNorm u
      _ = _ := by rw [norm_sub_rev B₀ B]
  have normalPrice : ‖N d‖ ≤ ‖N.comp R₀‖ * (‖B - B₀‖ * ‖u‖) := by
    change ‖(N.comp R₀) ((B₀ - B) u)‖ ≤ _
    exact ((N.comp R₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left rowPrice (norm_nonneg _))
  have errPrice : ‖err (P₀ u)‖ ≤ ‖err‖ * (‖P₀‖ * ‖u‖) :=
    (err.le_opNorm _).trans (mul_le_mul_of_nonneg_left (P₀.le_opNorm u) (norm_nonneg err))
  calc
    ‖W u - T u‖ = ‖N d - err (P₀ u)‖ := congrArg norm residual
    _ ≤ ‖N d‖ + ‖err (P₀ u)‖ := norm_sub_le _ _
    _ ≤ ‖N.comp R₀‖ * (‖B - B₀‖ * ‖u‖) + ‖err‖ * (‖P₀‖ * ‖u‖) :=
      add_le_add normalPrice errPrice
    _ = (‖N.comp R₀‖ * ‖B - B₀‖ + ‖err‖ * ‖P₀‖) * ‖u‖ := by ring
    _ ≤ (‖N.comp R₀‖ * ‖B - B₀‖ + ‖err‖ * ‖P₀‖) * (‖P‖ * ‖t‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm t) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

#print axioms physicalHermite_projected_strain_residual

/-- On the sampled collar, the variation of the physical row in Hermite
coordinates gains one factor of the ratio of the two widths at every order.
Only the value estimate uses the distance to the sampled center. -/
theorem physical_centered_rescaling_jet_price
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K)
    (inside : K ⊆ Ω) {c : X} (hc : c ∈ K)
    {N : ℕ} (first : 1 ≤ N) (smooth : ContDiffOn ℝ N f Ω)
    {d b M : ℝ} (hd : 0 < d) (fit : d ≤ b) (hM : 0 ≤ M)
    (jets : ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ K, b^k * ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ∀ Y : X, c + d • Y ∈ K → ∀ k ≤ N,
      ‖iteratedFDeriv ℝ k (fun Z : X => f (c + d • Z) - f c) Y‖ ≤
        M * (d / b) * (1 + ‖Y‖) := by
  have hb : 0 < b := hd.trans_le fit
  have ratio : 0 ≤ d / b := div_nonneg hd.le hb.le
  have cap : d / b ≤ 1 := (div_le_one hb).2 fit
  intro Y hY k hk
  by_cases zero : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    have slope (x : X) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ M / b := by
      apply (le_div_iff₀ hb).2
      simpa only [pow_one, norm_iteratedFDeriv_one, mul_comm] using jets 1 le_rfl first x hx
    have once : ContDiffOn ℝ 1 f Ω := smooth.of_le (by exact_mod_cast first)
    have move := convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (once.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp))
      slope hc hY
    calc
      ‖f (c + d • Y) - f c‖ ≤ (M/b) * ‖c + d • Y - c‖ := move
      _ = M * (d/b) * ‖Y‖ := by
        rw [show c + d • Y - c = d • Y by abel, norm_smul, Real.norm_of_nonneg hd.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM ratio)
  · let centered := f - fun _ : X => f c
    let shifted := fun x : X => centered (c + x)
    have reg : ContDiffAt ℝ k f (c + d • Y) :=
      (smooth.contDiffAt (op.mem_nhds (inside hY))).of_le (by exact_mod_cast hk)
    have drop : iteratedFDeriv ℝ k centered (c + d • Y) =
        iteratedFDeriv ℝ k f (c + d • Y) := by
      rw [show centered = f - fun _ : X => f c from rfl, iteratedFDeriv_sub_apply reg
        (contDiffAt_const : ContDiffAt ℝ k (fun _ : X => f c) (c + d • Y)),
        iteratedFDeriv_const_of_ne zero (f c), Pi.zero_apply, sub_zero]
    have shift : iteratedFDeriv ℝ k shifted (d • Y) =
        iteratedFDeriv ℝ k centered (c + d • Y) :=
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := centered) k c (d • Y)
    change ‖iteratedFDeriv ℝ k
      (shifted ∘ GlobalEmbedding.Continuation.slowDilation d hd.ne') Y‖ ≤ _
    rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shifted d hd k Y, shift, drop]
    have positive : 1 ≤ k := by omega
    have power : (d/b)^k ≤ d/b := by
      simpa only [pow_one] using pow_le_pow_of_le_one ratio cap positive
    have scale : (d/b)^k * b^k = d^k := by rw [← mul_pow, div_mul_cancel₀ _ hb.ne']
    calc
      d^k * ‖iteratedFDeriv ℝ k f (c + d • Y)‖ =
          (d/b)^k * (b^k * ‖iteratedFDeriv ℝ k f (c + d • Y)‖) := by rw [← mul_assoc, scale]
      _ ≤ (d/b)^k * M := mul_le_mul_of_nonneg_left (jets k positive hk _ hY) (pow_nonneg ratio _)
      _ ≤ (d/b) * M := mul_le_mul_of_nonneg_right power hM
      _ ≤ _ := by
        rw [mul_comm (d/b) M]
        exact le_mul_of_one_le_right (mul_nonneg hM ratio) (by linarith [norm_nonneg Y])

#print axioms physical_centered_rescaling_jet_price

/-- Applying the centered physical row to a Schwartz profile costs one more
power of the spatial weight. The estimate holds at the points of the original
collar in Hermite coordinates. -/
theorem physical_centered_row_schwartz_jet_price
    {X V F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : X → V →L[ℝ] F) {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K)
    (inside : K ⊆ Ω) {c : X} (hc : c ∈ K)
    {N : ℕ} (first : 1 ≤ N) (smooth : ContDiffOn ℝ N B Ω)
    {d b M : ℝ} (hd : 0 < d) (fit : d ≤ b) (hM : 0 ≤ M)
    (jets : ∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ K, b^k * ‖iteratedFDeriv ℝ k B x‖ ≤ M)
    (f : SchwartzMap X V) (q : ℕ) :
    ∀ Y : X, c + d • Y ∈ K → ∀ j ≤ N,
      ‖Y‖^q * ‖iteratedFDeriv ℝ j (fun Z : X => (B (c + d • Z) - B c) (f Z)) Y‖ ≤
        (2:ℝ)^N * M * (d/b) * ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ q i f + SchwartzMap.seminorm ℝ (q+1) i f) := by
  let arg := fun Z : X => c + d • Z
  let O := arg ⁻¹' Ω
  let row := fun Z : X => B (arg Z) - B c
  have affine : ContDiff ℝ ∞ arg := contDiff_const.add (contDiff_id.const_smul d)
  have opened : IsOpen O := op.preimage affine.continuous
  have reg : ContDiffOn ℝ N row O := by
    have base : ContDiffOn ℝ N (B ∘ arg) O :=
      smooth.comp (affine.of_le (by simp)).contDiffOn (fun _ hz => hz)
    exact base.sub contDiffOn_const
  have sf : ContDiffOn ℝ N (f : X → V) O := (f.smooth'.of_le (by simp)).contDiffOn
  let fee := fun i => SchwartzMap.seminorm ℝ q i f + SchwartzMap.seminorm ℝ (q+1) i f
  let total := ∑ i ∈ Finset.range (N+1), fee i
  have feeNN (i : ℕ) : 0 ≤ fee i := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have totalNN : 0 ≤ total := Finset.sum_nonneg fun i _ => feeNN i
  have factorNN : 0 ≤ M * (d/b) := mul_nonneg hM (div_nonneg hd.le (hd.le.trans fit))
  intro Y hY j hj
  have hO : Y ∈ O := inside hY
  have leib := norm_iteratedFDerivWithin_clm_apply reg sf opened.uniqueDiffOn hO
    (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j opened hO] at leib
  have profile (i : ℕ) (hi : i ≤ N) :
      (‖Y‖^q + ‖Y‖^(q+1)) * ‖iteratedFDeriv ℝ i (f : X → V) Y‖ ≤ total := by
    rw [add_mul]
    exact (add_le_add (SchwartzMap.le_seminorm ℝ q i f Y) (SchwartzMap.le_seminorm ℝ (q+1) i f Y)).trans
      (Finset.single_le_sum (fun k _ => feeNN k) (Finset.mem_range_succ_iff.mpr hi))
  change ‖Y‖^q * ‖iteratedFDeriv ℝ j (fun Z => row Z (f Z)) Y‖ ≤
    (2:ℝ)^N * M * (d/b) * total
  apply (mul_le_mul_of_nonneg_left leib (pow_nonneg (norm_nonneg Y) q)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (M * (d/b) * total) := by
      apply Finset.sum_le_sum
      intro i hi
      have ij := Finset.mem_range_succ_iff.mp hi
      have rowPrice : ‖iteratedFDeriv ℝ i row Y‖ ≤ M * (d/b) * (1 + ‖Y‖) :=
        physical_centered_rescaling_jet_price B op convex inside hc first smooth hd fit hM jets
          Y hY i (ij.trans hj)
      rw [iteratedFDerivWithin_of_isOpen i opened hO, iteratedFDerivWithin_of_isOpen (j-i) opened hO]
      let A := ‖iteratedFDeriv ℝ (j-i) (f : X → V) Y‖
      calc
        _ = (j.choose i : ℝ) * (‖Y‖^q * A * ‖iteratedFDeriv ℝ i row Y‖) := by dsimp only [A]; ring
        _ ≤ (j.choose i : ℝ) * (‖Y‖^q * A * (M * (d/b) * (1 + ‖Y‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rowPrice
            (mul_nonneg (pow_nonneg (norm_nonneg Y) _) (norm_nonneg _))) (Nat.cast_nonneg _)
        _ = (j.choose i : ℝ) * (M * (d/b) * ((‖Y‖^q + ‖Y‖^(q+1)) * A)) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (profile (j-i) ((Nat.sub_le j i).trans hj)) factorNN) (Nat.cast_nonneg _)
    _ = (2:ℝ)^j * (M * (d/b) * total) := by
      have binomial : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = 2^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [← Finset.sum_mul, binomial]
    _ ≤ (2:ℝ)^N * (M * (d/b) * total) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (mul_nonneg factorNN totalNN)
    _ = _ := by ring

#print axioms physical_centered_row_schwartz_jet_price

open CriticalEmbedding.Phase1 in
/-- The moving projection in one complementary column, read on the original
covector profile and a test in the center kernel. Its variation is exactly the
negative section applied to the physical row difference. The jet estimate uses
the measured derivatives of that same projection on the collar. -/
theorem physicalHermite_complement_projection_row
    {X S Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] Q) (c : X)
    (q : (B c).ker) (L : StrongDual ℝ S) (e : X) (a : SchwartzMap X (StrongDual ℝ X))
    {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K) (inside : K ⊆ Ω) (hc : c ∈ K)
    {N : ℕ} (first : 1 ≤ N) {d b M : ℝ} (hd : 0 < d) (fit : d ≤ b) (hM : 0 ≤ M) (w : ℕ) :
    let x := fun Y : X => c + d • Y
    let P := fun z => metricKernelProjection (H z) (B z)
    let R := fun z => metricRowRightInverse (H z) (B z)
    let f := SchwartzMap.postcompCLM ((ContinuousLinearMap.apply ℝ ℝ e).smulRight q.val) a
    let drift := fun Y => L (P (x Y) q.val - q.val) * (a Y e)
    (∀ Y, drift Y = -L (R (x Y) ((B (x Y) - B c) (f Y)))) ∧
      (ContDiffOn ℝ N P Ω →
        (∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, b^i * ‖iteratedFDeriv ℝ i P z‖ ≤ M) →
        ∀ Y, x Y ∈ K → ∀ k ≤ N, ‖Y‖^w * ‖iteratedFDeriv ℝ k drift Y‖ ≤
          ‖L‖ * ((2:ℝ)^N * M * (d/b) * ∑ i ∈ Finset.range (N+1),
            (SchwartzMap.seminorm ℝ w i f + SchwartzMap.seminorm ℝ (w+1) i f))) := by
  intro x P R f drift
  let G := fun Y => (P (x Y) - P c) (f Y)
  have profile (Y : X) : f Y = (a Y e) • q.val := rfl
  have frozen : P c q.val = q.val := metricKernelProjection_of_mem (H c) (B c) q.val q.property
  have read (Y : X) : L (G Y) = drift Y := by
    change L ((P (x Y) - P c) (f Y)) = L (P (x Y) q.val - q.val) * (a Y e)
    rw [profile, map_smul, map_smul, ContinuousLinearMap.sub_apply, frozen, smul_eq_mul, mul_comm]
  constructor
  · intro Y
    have kernel : B c (f Y) = 0 := by
      rw [profile, map_smul, show B c q.val = 0 from q.property, smul_zero]
    have fixed : P c (f Y) = f Y := metricKernelProjection_of_mem (H c) (B c) _ kernel
    have projected : P (x Y) (f Y) = f Y - R (x Y) (B (x Y) (f Y)) := rfl
    have value : G Y = -R (x Y) ((B (x Y) - B c) (f Y)) := by
      change (P (x Y) - P c) (f Y) = _
      rw [ContinuousLinearMap.sub_apply, fixed, projected, ContinuousLinearMap.sub_apply, kernel, sub_zero]
      abel
    exact (read Y).symm.trans ((congrArg L value).trans (map_neg L _))
  · intro reg jets Y hY k hk
    let O := x ⁻¹' Ω
    have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
    have opened : IsOpen O := op.preimage affine.continuous
    have base : ContDiffOn ℝ N (P ∘ x) O := reg.comp (affine.of_le (by simp)).contDiffOn (fun _ hz => hz)
    have smooth : ContDiffOn ℝ N G O :=
      (base.sub contDiffOn_const).clm_apply (f.smooth'.of_le (by simp)).contDiffOn
    have here : Y ∈ O := inside hY
    have readJet := L.norm_iteratedFDeriv_comp_left (smooth.contDiffAt (opened.mem_nhds here))
      (n := k) (by exact_mod_cast hk)
    have price := physical_centered_row_schwartz_jet_price P op convex inside hc first reg hd fit hM jets
      f w Y hY k hk
    rw [show drift = L ∘ G from funext (fun y => (read y).symm)]
    calc
      _ ≤ ‖Y‖^w * (‖L‖ * ‖iteratedFDeriv ℝ k G Y‖) :=
        mul_le_mul_of_nonneg_left readJet (pow_nonneg (norm_nonneg Y) w)
      _ = ‖L‖ * (‖Y‖^w * ‖iteratedFDeriv ℝ k G Y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left price (norm_nonneg L)

#print axioms physicalHermite_complement_projection_row

open CriticalEmbedding.Phase1 in
/-- The cutoff of the projected complementary column has a global jet price.
The coordinate and the center-kernel test enter through bounded evaluation
of the original covector profile. -/
theorem physicalHermite_cut_complement_projection_row
    {X S Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] Q) (c : X)
    (L : StrongDual ℝ S) (e : X) (a : SchwartzMap X (StrongDual ℝ X))
    {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K) (inside : K ⊆ Ω) (hc : c ∈ K)
    {N : ℕ} (first : 1 ≤ N) {d b M : ℝ} (hd : 0 < d) (fit : d ≤ b) (hM : 0 ≤ M)
    (χ : X → ℝ) (cutSmooth : ContDiff ℝ N χ) (support : tsupport χ ⊆ K)
    {bχ Cχ : ℝ} (hbχ : 0 < bχ)
    (cutJets : ∀ i ≤ N, ∀ z ∈ K, bχ^i * ‖iteratedFDeriv ℝ i χ z‖ ≤ Cχ) (w : ℕ) :
    let x := fun Y : X => c + d • Y
    let P := fun z => metricKernelProjection (H z) (B z)
    ContDiffOn ℝ N P Ω →
    (∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, b^i * ‖iteratedFDeriv ℝ i P z‖ ≤ M) →
    let cost := (2:ℝ)^N * ((max 1 (d/bχ))^N * Cχ) *
      (‖L‖ * ((2:ℝ)^N * M * (d/b) * ‖e‖ * ∑ i ∈ Finset.range (N+1),
        (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w+1) i a)))
    ∀ (q : (B c).ker) (Y : X) (k : ℕ), k ≤ N →
      ‖Y‖^w * ‖iteratedFDeriv ℝ k
        (fun Z => χ (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖ := by
  intro x P reg jets cost q Y k hk
  let ev : StrongDual ℝ (StrongDual ℝ X) := ContinuousLinearMap.apply ℝ ℝ e
  let T := ev.smulRight q.val
  let f := SchwartzMap.postcompCLM T a
  let drift := fun Z : X => L (P (x Z) q.val - q.val) * (a Z e)
  let size := ∑ i ∈ Finset.range (N+1),
    (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w+1) i a)
  let rowFee := (2:ℝ)^N * M * (d/b)
  let columnFee := ‖L‖ * (rowFee * ‖e‖ * size)
  let ratio := max 1 (d/bχ)
  let cutFee := ratio^N * Cχ
  have one : 1 ≤ ratio := le_max_left _ _
  have ratioNN := zero_le_one.trans one
  have hC : 0 ≤ Cχ := (norm_nonneg (χ c)).trans
    (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using cutJets 0 (Nat.zero_le N) c hc)
  have cutNN : 0 ≤ cutFee := mul_nonneg (pow_nonneg ratioNN _) hC
  have rowNN : 0 ≤ rowFee :=
    mul_nonneg (mul_nonneg (by positivity) hM) (div_nonneg hd.le (hd.le.trans fit))
  have sizeNN : 0 ≤ size := Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have colNN : 0 ≤ columnFee := mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg rowNN (norm_nonneg _)) sizeNN)
  have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  change ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z => χ (x Z) * drift Z) Y‖ ≤
    ((2:ℝ)^N * cutFee * columnFee) * ‖q.val‖
  by_cases hit : x Y ∈ K
  · have evNorm : ‖ev‖ ≤ ‖e‖ := by
      apply ev.opNorm_le_bound (norm_nonneg _)
      intro p
      change ‖p e‖ ≤ ‖e‖ * ‖p‖
      simpa only [mul_comm ‖e‖ ‖p‖] using p.le_opNorm e
    have normT : ‖T‖ ≤ ‖e‖ * ‖q.val‖ := (ev.norm_smulRight_apply q.val).le.trans
      (mul_le_mul_of_nonneg_right evNorm (norm_nonneg _))
    have slot (p i : ℕ) : SchwartzMap.seminorm ℝ p i f ≤
        (‖e‖ * ‖q.val‖) * SchwartzMap.seminorm ℝ p i a := by
      apply SchwartzMap.seminorm_le_bound ℝ p i f
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (apply_nonneg _ _))
      intro Z
      have read := T.norm_iteratedFDeriv_comp_left (a.smooth'.contDiffAt (x := Z)) (n := i) (by simp)
      calc
        _ ≤ ‖Z‖^p * (‖T‖ * ‖iteratedFDeriv ℝ i (a : X → StrongDual ℝ X) Z‖) :=
          mul_le_mul_of_nonneg_left read (pow_nonneg (norm_nonneg _) _)
        _ = ‖T‖ * (‖Z‖^p * ‖iteratedFDeriv ℝ i (a : X → StrongDual ℝ X) Z‖) := by ring
        _ ≤ _ := mul_le_mul normT (SchwartzMap.le_seminorm ℝ p i a Z)
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have profile : (∑ i ∈ Finset.range (N+1),
        (SchwartzMap.seminorm ℝ w i f + SchwartzMap.seminorm ℝ (w+1) i f)) ≤
        (‖e‖ * ‖q.val‖) * size := by
      dsimp only [size]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by simpa only [mul_add] using add_le_add (slot w i) (slot (w+1) i)
    have uncut (i : ℕ) (hi : i ≤ N) :
        ‖Y‖^w * ‖iteratedFDeriv ℝ i drift Y‖ ≤ columnFee * ‖q.val‖ := by
      have h := (physicalHermite_complement_projection_row H B c q L e a op convex inside hc
        first hd fit hM w).2 reg jets Y hit i hi
      exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left profile rowNN)
        (norm_nonneg L)).trans_eq (by dsimp only [columnFee]; ring))
    let O := x ⁻¹' Ω
    have opened : IsOpen O := op.preimage affine.continuous
    have here : Y ∈ O := inside hit
    have base : ContDiffOn ℝ N (P ∘ x) O := reg.comp (affine.of_le (by simp)).contDiffOn (fun _ hz => hz)
    have v : ContDiffOn ℝ N (fun Z => P (x Z) q.val - q.val) O :=
      (base.clm_apply contDiffOn_const).sub contDiffOn_const
    have coord : ContDiffOn ℝ N (fun Z => a Z e) O :=
      (ev.contDiff.comp (a.smooth'.of_le (by simp))).contDiffOn
    have regular : ContDiffOn ℝ N drift O := (L.contDiff.comp_contDiffOn v).mul coord
    have cutReg : ContDiffOn ℝ N (χ ∘ x) O := (cutSmooth.comp (affine.of_le (by simp))).contDiffOn
    have cutPrice (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i (χ ∘ x) Y‖ ≤ cutFee := by
      let shifted := fun z : X => χ (c + z)
      have move : iteratedFDeriv ℝ i shifted (d • Y) = iteratedFDeriv ℝ i χ (x Y) :=
        iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := χ) i c (d • Y)
      change ‖iteratedFDeriv ℝ i (shifted ∘ GlobalEmbedding.Continuation.slowDilation d hd.ne') Y‖ ≤ _
      rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shifted d hd i Y, move]
      have scale : (d/bχ)^i * bχ^i = d^i := by rw [← mul_pow, div_mul_cancel₀ _ hbχ.ne']
      have powers : (d/bχ)^i ≤ ratio^N :=
        (pow_le_pow_left₀ (div_nonneg hd.le hbχ.le) (le_max_right 1 _) i).trans (pow_le_pow_right₀ one hi)
      calc
        _ = (d/bχ)^i * (bχ^i * ‖iteratedFDeriv ℝ i χ (x Y)‖) := by rw [← mul_assoc, scale]
        _ ≤ cutFee := mul_le_mul powers (cutJets i hi _ hit)
          (mul_nonneg (pow_nonneg hbχ.le _) (norm_nonneg _)) (pow_nonneg ratioNN _)
    have product := norm_iteratedFDerivWithin_mul_le cutReg regular opened.uniqueDiffOn here
      (n := k) (by exact_mod_cast hk)
    rw [iteratedFDerivWithin_of_isOpen k opened here] at product
    apply (mul_le_mul_of_nonneg_left product (pow_nonneg (norm_nonneg Y) w)).trans
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * (cutFee * (columnFee * ‖q.val‖)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [iteratedFDerivWithin_of_isOpen i opened here, iteratedFDerivWithin_of_isOpen (k-i) opened here]
        calc
          _ = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (χ ∘ x) Y‖ *
              (‖Y‖^w * ‖iteratedFDeriv ℝ (k-i) drift Y‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul (cutPrice i ((Finset.mem_range_succ_iff.mp hi).trans hk))
              (uncut (k-i) ((Nat.sub_le k i).trans hk))
              (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) cutNN) (Nat.cast_nonneg _)
      _ = (2:ℝ)^k * (cutFee * (columnFee * ‖q.val‖)) := by
        have binomial : (∑ i ∈ Finset.range (k+1), (k.choose i : ℝ)) = 2^k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [← Finset.sum_mul, binomial]
      _ ≤ (2:ℝ)^N * (cutFee * (columnFee * ‖q.val‖)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk) (mul_nonneg cutNN (mul_nonneg colNN (norm_nonneg _)))
      _ = _ := by ring
  · have off : x Y ∉ tsupport χ := fun h => hit (support h)
    have zeroCut : (χ ∘ x) =ᶠ[𝓝 Y] (0 : X → ℝ) :=
      (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto affine.continuous.continuousAt
    have zeroProduct : (fun Z => χ (x Z) * drift Z) =ᶠ[𝓝 Y] (0 : X → ℝ) := by
      filter_upwards [zeroCut] with Z hz
      change χ (x Z) = 0 at hz
      simp only [hz, zero_mul, Pi.zero_apply]
    have zeroJet : iteratedFDeriv ℝ k (fun Z => χ (x Z) * drift Z) Y = 0 := by
      simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (zeroProduct.iteratedFDeriv ℝ k).eq_of_nhds
    rw [zeroJet, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) cutNN) colNN) (norm_nonneg _)

#print axioms physicalHermite_cut_complement_projection_row

section PurchasedProjection

open CriticalEmbedding.Phase1 CriticalEmbedding.Convergence

variable {n : ℕ} {S Q : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
local notation "X" => E n
local notation "Width" => {t : ℝ // 0 < t}

/-- The physical row and its sampled right inverses pay for the projection in
the cut complementary column. The projection price is chosen before the row,
the collar, the Hermite profile, and the test in the center kernel. -/
theorem exists_physicalHermite_cut_complement_projection_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (R_B Mrow : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : Width) (Ω K : Set X) (B : X → S →L[ℝ] Q),
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (B x)) →
      ContDiffOn ℝ ∞ B Ω →
      (∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, (b:ℝ)^i * ‖iteratedFDeriv ℝ i B z‖ ≤ Mrow) →
      (∀ z ∈ K, ∃ R : Q →L[ℝ] S, (B z).comp R = ContinuousLinearMap.id ℝ Q ∧ ‖R‖ ≤ R_B) →
      ∀ (c : X), c ∈ K → ∀ (d : ℝ), 0 < d → d ≤ (b:ℝ) →
      ∀ (χ : X → ℝ) (bχ : Width) (Cχ : ℝ),
        ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (L : StrongDual ℝ S) (e : X) (a : SchwartzMap X (StrongDual ℝ X)) (w : ℕ),
        let x := fun Y : X => c + d • Y
        let P := fun z => metricKernelProjection met (B z)
        let cost := (2:ℝ)^N * ((max 1 (d/(bχ:ℝ)))^N * Cχ) *
          (‖L‖ * ((2:ℝ)^N * M * (d/(b:ℝ)) * ‖e‖ * ∑ i ∈ Finset.range (N+1),
            (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w+1) i a)))
        ∀ (q : (B c).ker) (Y : X) (k : ℕ), k ≤ N →
          ‖Y‖^w * ‖iteratedFDeriv ℝ k
            (fun Z => χ (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖ := by
  obtain ⟨M,hM,buy⟩ := exists_metricKernelProjection_field_jet_price (n := n) (W := Q)
    met positive R_B Mrow N
  refine ⟨M,hM,?_⟩
  intro b Ω K B op convex inside onto smooth rows inverses c hc d hd fit χ bχ Cχ cut support L e a w
  have proj := buy b Ω K B op inside onto smooth rows inverses
  exact physicalHermite_cut_complement_projection_row (fun _ => met) B c L e a
    op convex inside hc first hd fit hM χ
    ((contDiffOn_univ.mp cut.smooth).of_le (by simp)) support bχ.property
    (fun i hi z _ => cut.budget.2.2 i hi z (Set.mem_univ z)) w
    (proj.smooth.of_le (by simp)) (fun i _ hi z hz => proj.budget.2.2 i hi z hz)

#print axioms exists_physicalHermite_cut_complement_projection_price

private theorem physical_unit_jet_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} {O : Set X} {f : X → F} {Y : X} {M : ℝ} (smooth : ContDiffOn ℝ ∞ f O)
    (nn : 0 ≤ M) (bound : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f Y‖ ≤ M) :
    ForcingJet N ⟨1,one_pos⟩ O {Y} f M := by
  refine ⟨smooth,smooth.of_le (by simp),nn,?_⟩
  intro i hi Z hZ
  have same : Z = Y := Set.mem_singleton_iff.mp hZ
  subst Z
  simpa using bound i hi

private theorem physical_rescaled_jet_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} (f : X → F) (c Y : X) {d : ℝ} (hd : 0 < d) (b : Width)
    {M : ℝ} (bound : ∀ i ≤ N, (b:ℝ)^i * ‖iteratedFDeriv ℝ i f (c+d • Y)‖ ≤ M)
    (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv ℝ i (fun Z : X => f (c+d • Z)) Y‖ ≤ (max 1 (d/(b:ℝ)))^N * M := by
  let shifted := fun z : X => f (c+z)
  change ‖iteratedFDeriv ℝ i (shifted ∘ GlobalEmbedding.Continuation.slowDilation d hd.ne') Y‖ ≤ _
  rw [GlobalEmbedding.Continuation.norm_iteratedFDeriv_slowDilation shifted d hd i Y]
  have shift : iteratedFDeriv ℝ i shifted (d • Y) = iteratedFDeriv ℝ i f (c+d • Y) :=
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) i c (d • Y)
  rw [shift]
  have scale : (d/(b:ℝ))^i * (b:ℝ)^i = d^i := by rw [← mul_pow,div_mul_cancel₀ _ b.property.ne']
  have powers : (d/(b:ℝ))^i ≤ (max 1 (d/(b:ℝ)))^N :=
    (pow_le_pow_left₀ (div_nonneg hd.le b.property.le) (le_max_right 1 _) i).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hi)
  calc
    _ = (d/(b:ℝ))^i * ((b:ℝ)^i * ‖iteratedFDeriv ℝ i f (c+d • Y)‖) := by rw [← mul_assoc,scale]
    _ ≤ _ := mul_le_mul powers (bound i hi)
      (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _))
      (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _)

private theorem physicalHermite_cut_row_composition_bound
    (B : X → S →L[ℝ] Q) (P : X → S →L[ℝ] S) (R₀ : Q →L[ℝ] S) (c : X)
    {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K) (inside : K ⊆ Ω) (hc : c ∈ K)
    (b bχ : Width) {N : ℕ} (first : 1 ≤ N) {d : ℝ} (hd : 0 < d) (fit : d ≤ (b:ℝ))
    {MB MP Cχ : ℝ} (smooth : ContDiffOn ℝ ∞ B Ω)
    (row : ∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, (b:ℝ)^i * ‖iteratedFDeriv ℝ i B z‖ ≤ MB)
    (proj : ForcingJet N b Ω K P MP)
    (χ : X → ℝ) (cut : ForcingJet N bχ univ univ χ Cχ) (supp : tsupport χ ⊆ K)
    (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ) :
    let x := fun Y : X => c + d • Y
    let price := ((2:ℝ)^N)^4 * ((max 1 (d/(bχ:ℝ)))^N * Cχ) *
      |m| * ‖L‖ * ‖R₀‖ * MP^2 * MB * (d/(b:ℝ)^2)
    let rectangle := ∑ i ∈ Finset.range (N+1),
      (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
        SchwartzMap.seminorm ℝ (w+2) i p)
    ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
      ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
        χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
        price * ‖t‖ * rectangle := by
  intro x price rectangle t Y k hk
  let O := x ⁻¹' Ω
  let grow := 1 + ‖Y‖
  let cutFee := (max 1 (d/(bχ:ℝ)))^N * Cχ
  let quad := ∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i (p : X → ℝ) Y‖
  have hB : 0 ≤ MB := (mul_nonneg (pow_nonneg b.property.le 1) (norm_nonneg _)).trans
    (row 1 le_rfl first c hc)
  have hP := proj.budget.2.1
  have hχ := cut.budget.2.1
  have cutNN : 0 ≤ cutFee := mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left 1 _)) _) hχ
  have priceNN : 0 ≤ price := by
    change 0 ≤ ((2:ℝ)^N)^4 * cutFee * |m| * ‖L‖ * ‖R₀‖ * MP^2 * MB * (d/(b:ℝ)^2)
    have hb := b.property
    positivity
  have rectNN : 0 ≤ rectangle := Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))) (apply_nonneg _ _)
  have affine : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul d)
  by_cases hit : x Y ∈ K
  · have here : Y ∈ O := inside hit
    have small : ({Y} : Set X) ⊆ O := Set.singleton_subset_iff.mpr here
    have opened : IsOpen O := op.preimage affine.continuous
    have regP : ContDiffOn ℝ ∞ (P ∘ x) O := proj.smooth.comp affine.contDiffOn (fun _ hz => hz)
    have regB : ContDiffOn ℝ ∞ (B ∘ x) O := smooth.comp affine.contDiffOn (fun _ hz => hz)
    have ratio := div_nonneg hd.le b.property.le
    have growth : 0 ≤ grow := by dsimp only [grow]; positivity
    let unit : Width := ⟨1,one_pos⟩
    have deltaP : ForcingJet N unit O {Y} (fun Z => P (x Z)-P c) (MP*(d/(b:ℝ))*grow) :=
      physical_unit_jet_at (regP.sub contDiffOn_const) (mul_nonneg (mul_nonneg hP ratio) growth)
        (physical_centered_rescaling_jet_price P op convex inside hc first (proj.smooth.of_le (by simp))
          hd fit hP (fun i _ hi z hz => proj.budget.2.2 i hi z hz) Y hit)
    have deltaB : ForcingJet N unit O {Y} (fun Z => B (x Z)-B c) (MB*(d/(b:ℝ))*grow) :=
      physical_unit_jet_at (regB.sub contDiffOn_const) (mul_nonneg (mul_nonneg hB ratio) growth)
        (physical_centered_rescaling_jet_price B op convex inside hc first (smooth.of_le (by simp))
          hd fit hB row Y hit)
    have pAt : ForcingJet N unit O {Y} (P ∘ x) MP := by
      apply physical_unit_jet_at regP hP
      intro i hi
      have paid := physical_rescaled_jet_at P c Y hd b (fun j hj => proj.budget.2.2 j hj _ hit) i hi
      simp only [max_eq_left ((div_le_one b.property).mpr fit),one_pow,one_mul] at paid
      exact paid
    let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S t
    have eNorm : ‖ev‖ ≤ ‖t‖ := by
      apply ev.opNorm_le_bound (norm_nonneg _)
      intro A
      change ‖A t‖ ≤ ‖t‖ * ‖A‖
      simpa only [mul_comm ‖t‖ ‖A‖] using A.le_opNorm t
    have pt := (ForcingJet.linear opened small ev pAt).increase (mul_le_mul_of_nonneg_right eNorm hP)
    have difference := ForcingJet.bilinear opened small (ContinuousLinearMap.id ℝ (S →L[ℝ] Q))
      ContinuousLinearMap.norm_id_le deltaB pt
    have lifted := ForcingJet.linear opened small R₀ difference
    have moving := ForcingJet.bilinear opened small (ContinuousLinearMap.id ℝ (S →L[ℝ] S))
      ContinuousLinearMap.norm_id_le deltaP lifted
    have reading := ForcingJet.linear opened small L moving
    have profile : ForcingJet N unit O {Y} (p : X → ℝ) quad := by
      apply physical_unit_jet_at p.smooth'.contDiffOn (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      intro i hi
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (p : X → ℝ) Y‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range_succ_iff.mpr hi)
    have cutAt : ForcingJet N unit O {Y} (χ ∘ x) cutFee :=
      physical_unit_jet_at ((contDiffOn_univ.mp cut.smooth).comp affine).contDiffOn cutNN
        (physical_rescaled_jet_at χ c Y hd bχ (fun i hi => cut.budget.2.2 i hi _ (Set.mem_univ _)))
    have full := ForcingJet.product opened small cutAt
      (ForcingJet.scale opened small (m/d) (ForcingJet.product opened small profile reading))
    have paid := full.budget.2.2 k hk Y (Set.mem_singleton Y)
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (fun Z =>
      χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
      (2:ℝ)^N * cutFee * (|m/d| * ((2:ℝ)^N * quad *
        (‖L‖ * ((2:ℝ)^N * (MP*(d/(b:ℝ))*grow) *
          (‖R₀‖ * ((2:ℝ)^N * (MB*(d/(b:ℝ))*grow) * (‖t‖*MP))))))) at paid
    rw [one_pow,one_mul] at paid
    have weights : (‖Y‖^w * grow^2) * quad ≤ rectangle := by
      dsimp only [quad,rectangle]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ‖Y‖^w * ‖iteratedFDeriv ℝ i (p : X → ℝ) Y‖ +
            2 * (‖Y‖^(w+1) * ‖iteratedFDeriv ℝ i (p : X → ℝ) Y‖) +
            ‖Y‖^(w+2) * ‖iteratedFDeriv ℝ i (p : X → ℝ) Y‖ := by
          dsimp only [grow]
          rw [pow_succ ‖Y‖ (w+1),pow_succ ‖Y‖ w]
          ring
        _ ≤ _ := add_le_add (add_le_add (SchwartzMap.le_seminorm ℝ w i p Y)
          (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ (w+1) i p Y) (by norm_num)))
          (SchwartzMap.le_seminorm ℝ (w+2) i p Y)
    apply (mul_le_mul_of_nonneg_left paid (pow_nonneg (norm_nonneg _) _)).trans
    calc
      _ = (price * ‖t‖) * ((‖Y‖^w * grow^2) * quad) := by
        change _ = (((2:ℝ)^N)^4 * cutFee * |m| * ‖L‖ * ‖R₀‖ * MP^2 *
          MB * (d/(b:ℝ)^2) * ‖t‖) * ((‖Y‖^w * grow^2) * quad)
        rw [abs_div,abs_of_pos hd]
        field_simp [hd.ne',b.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left weights (mul_nonneg priceNN (norm_nonneg _))
  · have off : x Y ∉ tsupport χ := fun h => hit (supp h)
    have zeroCut : (χ ∘ x) =ᶠ[𝓝 Y] (0 : X → ℝ) :=
      (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto affine.continuous.continuousAt
    have zeroGerm : (fun Z => χ (x Z) * ((m/d) *
        (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) =ᶠ[𝓝 Y] (0 : X → ℝ) := by
      filter_upwards [zeroCut] with Z hz
      change χ (x Z) = 0 at hz
      simp only [hz,zero_mul,Pi.zero_apply]
    rw [(zeroGerm.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg priceNN (norm_nonneg _)) rectNN

/-- The projected ordinary column on the center normal section is read on
the physical row variation. Both centered differences keep their factors of
the Hermite width. The original scalar quadrature pays the two spatial
weights left by those differences. -/
theorem physicalHermite_cut_normal_row_variation_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] Q) (c : X)
    {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K) (inside : K ⊆ Ω) (hc : c ∈ K)
    (b bχ : Width) {N : ℕ} (first : 1 ≤ N) {d : ℝ} (hd : 0 < d) (fit : d ≤ (b:ℝ))
    {MB MP Cχ : ℝ} (smooth : ContDiffOn ℝ ∞ B Ω)
    (row : ∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, (b:ℝ)^i * ‖iteratedFDeriv ℝ i B z‖ ≤ MB)
    (proj : ForcingJet N b Ω K (fun z => metricKernelProjection met (B z)) MP)
    (χ : X → ℝ) (cut : ForcingJet N bχ univ univ χ Cχ) (supp : tsupport χ ⊆ K)
    (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ) :
    let x := fun Y : X => c + d • Y
    let P := fun z => metricKernelProjection met (B z)
    let R₀ := metricRowRightInverse met (B c)
    let price := ((2:ℝ)^N)^4 * ((max 1 (d/(bχ:ℝ)))^N * Cχ) *
      |m| * ‖L‖ * ‖R₀‖ * MP^2 * MB * (d/(b:ℝ)^2)
    let rectangle := ∑ i ∈ Finset.range (N+1),
      (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
        SchwartzMap.seminorm ℝ (w+2) i p)
    ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
      ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
        χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
        price * ‖t‖ * rectangle := by
  exact physicalHermite_cut_row_composition_bound B (fun z => metricKernelProjection met (B z))
    (metricRowRightInverse met (B c)) c op convex inside hc b bχ first hd fit smooth row proj χ cut supp m p L w

#print axioms physicalHermite_cut_normal_row_variation_price

/-- Buy the moving projection before the physical row is chosen. At the
center the purchased right inverse pays for the actual metric section in
the cut normal column, with its original profile and both row differences. -/
theorem exists_physicalHermite_cut_normal_row_variation_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (R_B Mrow : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ MP : ℝ, 0 ≤ MP ∧ ∀ (b : Width) (Ω K : Set X) (B : X → S →L[ℝ] Q),
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → (∀ x ∈ Ω, Function.Surjective (B x)) →
      ContDiffOn ℝ ∞ B Ω →
      (∀ i, 1 ≤ i → i ≤ N → ∀ z ∈ K, (b:ℝ)^i * ‖iteratedFDeriv ℝ i B z‖ ≤ Mrow) →
      (∀ z ∈ K, ∃ R : Q →L[ℝ] S, (B z).comp R = ContinuousLinearMap.id ℝ Q ∧ ‖R‖ ≤ R_B) →
      ∀ (c : X), c ∈ K → ∀ (d : ℝ), 0 < d → d ≤ (b:ℝ) →
      ∀ (χ : X → ℝ) (bχ : Width) (Cχ : ℝ), ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ),
        let x := fun Y : X => c + d • Y
        let P := fun z => metricKernelProjection met (B z)
        let R₀ := metricRowRightInverse met (B c)
        let price := ((2:ℝ)^N)^4 * ((max 1 (d/(bχ:ℝ)))^N * Cχ) *
          |m| * ‖L‖ * ((1+MP)*R_B) * MP^2 * Mrow * (d/(b:ℝ)^2)
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
          ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
            χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
            price * ‖t‖ * rectangle := by
  obtain ⟨MP,hP,buy⟩ := exists_metricKernelProjection_field_jet_price (n := n) (W := Q)
    met positive R_B Mrow N
  refine ⟨MP,hP,?_⟩
  intro b Ω K B op convex inside onto smooth row inverses c hc d hd fit χ bχ Cχ cut supp m p L w
  intro x P R₀ price rectangle t Y k hk
  have proj := buy b Ω K B op inside onto smooth row inverses
  have center : ‖P c‖ ≤ MP := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using proj.budget.2.2 0 (Nat.zero_le N) c hc
  obtain ⟨R,right,bound⟩ := inverses c hc
  have transfer : R₀ = (ContinuousLinearMap.id ℝ S - P c).comp R := by
    apply ContinuousLinearMap.ext
    intro v
    have restore : B c (R v) = v := DFunLike.congr_fun right v
    change R₀ v = R v - (R v - R₀ (B c (R v)))
    rw [restore,sub_sub_cancel]
  have sectionBound : ‖R₀‖ ≤ (1+MP)*R_B := by
    rw [transfer]
    exact ((ContinuousLinearMap.id ℝ S - P c).opNorm_comp_le R).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le center))
        bound (norm_nonneg R) (add_nonneg zero_le_one hP))
  have base := physicalHermite_cut_normal_row_variation_price met B c op convex inside hc b bχ
    first hd fit smooth row proj χ cut supp m p L w t Y k hk
  apply base.trans
  let prefactor := ((2:ℝ)^N)^4 * ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖
  change prefactor * ‖R₀‖ * MP^2 * Mrow * (d/(b:ℝ)^2) * ‖t‖ * rectangle ≤
    prefactor * ((1+MP)*R_B) * MP^2 * Mrow * (d/(b:ℝ)^2) * ‖t‖ * rectangle
  have rectNN : 0 ≤ rectangle := Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))) (apply_nonneg _ _)
  have rowNN : 0 ≤ Mrow := (mul_nonneg (pow_nonneg b.property.le 1) (norm_nonneg _)).trans
    (row 1 le_rfl first c hc)
  have preNN : 0 ≤ prefactor := by
    have cutNN := cut.budget.2.1
    have wide : 0 ≤ max 1 (d/(bχ:ℝ)) := zero_le_one.trans (le_max_left _ _)
    dsimp only [prefactor]
    positivity
  apply mul_le_mul_of_nonneg_right _ rectNN
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg t)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hd.le (sq_nonneg _))
  apply mul_le_mul_of_nonneg_right _ rowNN
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sectionBound preNN) (sq_nonneg MP)

#print axioms exists_physicalHermite_cut_normal_row_variation_price

end PurchasedProjection

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport


namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

section PhysicalNormalVariation

open GlobalEmbedding.Paper GlobalEmbedding.NormalPolar CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.FirstJetClass CriticalEmbedding.Installation.NativeAccelerationJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance phtChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance phtChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance phtFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y₀" => E (criticalDim n)
local notation "Q" => E q
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Width" => {s : ℝ // 0 < s}

private theorem exists_physicalHermite_geometry_row_cost
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (Rrows R_B : ℝ) (N : ℕ) :
    ∃ MB : ℝ, 0 ≤ MB ∧ ∀ (b : Width) (Ω K : Set X) (Δ : ℝ), 0 ≤ Δ → IsOpen Ω → K ⊆ Ω →
      ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : X → Y₀) (frame : X → Q →L[ℝ] Y₀) (strength : X → Q →L[ℝ] Q),
      PhysicalSourceRowGeometry tensor μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      let B := physicalMaterialShapeRow tensor μ G frame strength
      (∀ j, 1 ≤ j → j ≤ N → ∀ z ∈ K, (b:ℝ)^j * ‖iteratedFDeriv ℝ j B z‖ ≤ MB*Δ) ∧
        (∀ z ∈ K, ∃ R : Q →L[ℝ] S, (B z).comp R = ContinuousLinearMap.id ℝ Q ∧ ‖R‖ ≤ R_B) := by
  classical
  let reads : (Fin q → Form) →L[ℝ] (Fin q → StrongDual ℝ S) :=
    ContinuousLinearMap.pi fun i => (integerFeedbackStressRead tensor).comp (ContinuousLinearMap.proj i)
  let A : (Fin q → Form) →L[ℝ] (S →L[ℝ] Q) :=
    ((ContinuousLinearMap.compL ℝ S (Fin q → ℝ) Q)
      (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.piEquivL ℝ S (fun _ : Fin q => ℝ)).toContinuousLinearMap.comp reads)
  let MB := ‖A‖ * max 0 Rrows
  have hMB : 0 ≤ MB := mul_nonneg (norm_nonneg A) (le_max_left _ _)
  refine ⟨MB,hMB,?_⟩
  intro b Ω K Δ hΔ op inside μ cG G₀ F₀ E₀ G frame strength geo B
  let row := fun i : Fin q => normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)
  let H := fun z (i : Fin q) => row i z
  have reg : ContDiffOn ℝ ∞ H Ω := contDiffOn_pi.mpr geo.components
  have localBill (j : ℕ) (hp : 1 ≤ j) (hj : j ≤ N) (z : X) (hz : z ∈ K) :
      (b:ℝ)^j * ‖iteratedFDeriv ℝ j B z‖ ≤ MB*Δ := by
    have atZ : ContDiffAt ℝ j H z := (reg.contDiffAt (op.mem_nhds (inside hz))).of_le (by simp)
    have all : ‖iteratedFDeriv ℝ j H z‖ ≤ ∑ i, ‖iteratedFDeriv ℝ j (row i) z‖ := by
      apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
      intro u
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      let pr : (Fin q → Form) →L[ℝ] Form := ContinuousLinearMap.proj i
      have slot : (iteratedFDeriv ℝ j H z u) i = iteratedFDeriv ℝ j (row i) z u := by
        change pr.compContinuousMultilinearMap (iteratedFDeriv ℝ j H z) u =
          iteratedFDeriv ℝ j (pr ∘ H) z u
        rw [pr.iteratedFDeriv_comp_left atZ le_rfl]
      rw [slot]
      exact ((iteratedFDeriv ℝ j (row i) z).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ j (row l) z‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) (by positivity))
    change (b:ℝ)^j * ‖iteratedFDeriv ℝ j (A ∘ H) z‖ ≤ _
    rw [A.iteratedFDeriv_comp_left atZ le_rfl]
    calc
      _ ≤ (b:ℝ)^j * (‖A‖ * ∑ i, ‖iteratedFDeriv ℝ j (row i) z‖) :=
        mul_le_mul_of_nonneg_left ((A.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_left all (norm_nonneg A))) (pow_nonneg b.property.le _)
      _ = ‖A‖ * (∑ i, (b:ℝ)^j * ‖iteratedFDeriv ℝ j (row i) z‖) := by rw [← Finset.mul_sum]; ring
      _ ≤ ‖A‖ * (Rrows*Δ) := mul_le_mul_of_nonneg_left (geo.rows j hp hj z hz) (norm_nonneg A)
      _ ≤ MB*Δ := by
        dsimp only [MB]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ) (norm_nonneg A)
  let h := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let R := fun z => metricRowRightInverse h (B z)
  have right (z : X) (hz : z ∈ K) : Function.RightInverse (R z) (B z) :=
    metricRowRightInverse_rightInverse h (fun v hv => real_inner_self_pos.mpr hv) (B z) (geo.onto z (inside hz))
  exact ⟨localBill,fun z hz => ⟨R z,ContinuousLinearMap.ext (right z hz),geo.inverse z hz⟩⟩

private theorem physicalHermite_geometry_cut_price_from_projection
    (chosen : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] Q) (c : X)
    {Ω K : Set X} (op : IsOpen Ω) (convex : Convex ℝ K) (inside : K ⊆ Ω) (hc : c ∈ K)
    (b bχ : Width) {N : ℕ} (first : 1 ≤ N) {d : ℝ} (hd : 0 < d) (fit : d ≤ (b:ℝ))
    {MB MP Δ R_B Cχ : ℝ} (hMB : 0 ≤ MB) (hΔ : 0 ≤ Δ) (smooth : ContDiffOn ℝ ∞ B Ω)
    (localBill : ∀ j, 1 ≤ j → j ≤ N → ∀ z ∈ K, (b:ℝ)^j * ‖iteratedFDeriv ℝ j B z‖ ≤ MB*Δ)
    (proj : ForcingJet N b Ω K (fun z => metricKernelProjection (chosen z) (B z)) MP)
    (sectionAt : ∃ R : Q →L[ℝ] S, (B c).comp R = ContinuousLinearMap.id ℝ Q ∧ ‖R‖ ≤ R_B)
    (χ : X → ℝ) (cut : ForcingJet N bχ univ univ χ Cχ) (supp : tsupport χ ⊆ K)
    (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ) :
    let x := fun Y : X => c + d • Y
    let P := fun z => metricKernelProjection (chosen z) (B z)
    let R₀ := metricRowRightInverse (chosen c) (B c)
    let cap := (1+MP)*max 0 R_B
    let rectangle := ∑ i ∈ Finset.range (N+1),
      (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
        SchwartzMap.seminorm ℝ (w+2) i p)
    ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
      ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
        χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
        ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖ * (((2:ℝ)^N)^4 * cap * MP^2 * MB) *
          (Δ*d/(b:ℝ)^2) * ‖t‖ * rectangle := by
  intro x P R₀ cap rectangle t Y k hk
  obtain ⟨R,right,bound⟩ := sectionAt
  have centerP : ‖P c‖ ≤ MP := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using proj.budget.2.2 0 (Nat.zero_le N) c hc
  have transfer : R₀ = (ContinuousLinearMap.id ℝ S - P c).comp R := by
    apply ContinuousLinearMap.ext
    intro v
    have restore : B c (R v) = v := DFunLike.congr_fun right v
    change R₀ v = R v - (R v - R₀ (B c (R v)))
    rw [restore,sub_sub_cancel]
  have center : ‖R₀‖ ≤ cap := by
    rw [transfer]
    exact ((ContinuousLinearMap.id ℝ S - P c).opNorm_comp_le R).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le centerP))
        (bound.trans (le_max_right _ _)) (norm_nonneg R) (add_nonneg zero_le_one proj.budget.2.1))
  have paid := physicalHermite_cut_row_composition_bound B P R₀ c op convex inside hc b bχ
    first hd fit smooth localBill proj χ cut supp m p L w t Y k hk
  apply paid.trans
  let pre := ((2:ℝ)^N)^4 * ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖
  have preNN : 0 ≤ pre := by
    have hχ := cut.budget.2.1
    have hwide : 0 ≤ max 1 (d/(bχ:ℝ)) := zero_le_one.trans (le_max_left _ _)
    dsimp only [pre]
    positivity
  have rectNN : 0 ≤ rectangle := Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))) (apply_nonneg _ _)
  calc
    _ ≤ pre * cap * MP^2 * (MB*Δ) * (d/(b:ℝ)^2) * ‖t‖ * rectangle := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left center preNN) (sq_nonneg MP))
          (mul_nonneg hMB hΔ)) (div_nonneg hd.le (sq_nonneg _))) (norm_nonneg t)) rectNN
    _ = _ := by dsimp only [pre]; ring

/-- The actual component rows carry an extra factor of Δ at every positive
order. Use it in the row difference inside the cut normal column, while
pricing the moving projection before the geometry or the profile is given. -/
theorem exists_physicalHermite_geometry_normal_row_variation_price
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (Rrows R_B : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Width) (Ω K : Set X) (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : X → Y₀)
        (frame : X → Q →L[ℝ] Y₀) (strength : X → Q →L[ℝ] Q),
      PhysicalSourceRowGeometry tensor μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b:ℝ) →
      ∀ (χ : X → ℝ) (bχ : Width) (Cχ : ℝ), ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ),
        let B := physicalMaterialShapeRow tensor μ G frame strength
        let P := fun z => metricKernelProjection met (B z)
        let R₀ := metricRowRightInverse met (B c)
        let x := fun Y : X => c + d • Y
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
          ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
            χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
            ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖ * C * (Δ*d/(b:ℝ)^2) * ‖t‖ * rectangle := by
  obtain ⟨MB,hMB,rows⟩ := exists_physicalHermite_geometry_row_cost (q := q) tensor Rrows R_B N
  obtain ⟨MP,hP,buy⟩ := exists_metricKernelProjection_field_jet_price (n := n) (W := Q)
    met positive R_B MB N
  let cap := (1+MP)*max 0 R_B
  have capNN : 0 ≤ cap := mul_nonneg (add_nonneg zero_le_one hP) (le_max_left _ _)
  refine ⟨((2:ℝ)^N)^4 * cap * MP^2 * MB, by positivity, ?_⟩
  intro b Ω K Δ hΔ Δone op convex inside μ cG G₀ F₀ E₀ G frame strength geo c hc d hd fit
    χ bχ Cχ cut supp m p L w B P R₀ x rectangle t Y k hk
  obtain ⟨localBill,sections⟩ := rows b Ω K Δ hΔ op inside μ cG G₀ F₀ E₀ G frame strength geo
  have proj := buy b Ω K B op inside geo.onto geo.rowSmooth
    (fun j hp hj z hz => (localBill j hp hj z hz).trans (mul_le_of_le_one_right hMB Δone)) sections
  exact physicalHermite_geometry_cut_price_from_projection (fun _ => met) B c op convex inside hc b bχ
    first hd fit hMB hΔ geo.rowSmooth localBill proj (sections c hc) χ cut supp m p L w t Y k hk

#print axioms exists_physicalHermite_geometry_normal_row_variation_price

end PhysicalNormalVariation

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport

namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport

section VaryingNormalDimension

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 CriticalEmbedding.Convergence

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y₀" => E (criticalDim n)
local notation "Width" => {s : ℝ // 0 < s}

/-- One fee covers all normal dimensions of rooms on the fixed stress space.
Surjectivity of the actual center row places its dimension in the finite sum. -/
theorem exists_physicalHermite_geometry_normal_row_variation_price_all_ranks
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (Rrows R_B : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (b : Width) (Ω K : Set X) (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : X → Y₀)
        (frame : X → E q →L[ℝ] Y₀) (strength : X → E q →L[ℝ] E q),
      PhysicalSourceRowGeometry tensor μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b:ℝ) →
      ∀ (χ : X → ℝ) (bχ : Width) (Cχ : ℝ), ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ),
        let B := physicalMaterialShapeRow tensor μ G frame strength
        let P := fun z => metricKernelProjection met (B z)
        let R₀ := metricRowRightInverse met (B c)
        let x := fun Y : X => c + d • Y
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
          ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
            χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
            ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖ * C * (Δ*d/(b:ℝ)^2) * ‖t‖ * rectangle := by
  classical
  choose fee feeNN buy using fun j : Fin (Module.finrank ℝ S + 1) =>
    exists_physicalHermite_geometry_normal_row_variation_price (q := j.val)
      tensor met positive Rrows R_B N first
  refine ⟨∑ j, fee j, Finset.sum_nonneg (fun j _ => feeNN j), ?_⟩
  intro q b Ω K Δ hΔ Δone op convex inside μ cG G₀ F₀ E₀ G frame strength geo c hc d hd fit
    χ bχ Cχ cut supp m p L w B P R₀ x rectangle t Y k hk
  have dimension : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) ≤ Module.finrank ℝ S :=
    LinearMap.finrank_le_finrank_of_surjective (f := (B c).toLinearMap) (geo.onto c (inside hc))
  rw [finrank_euclideanSpace_fin] at dimension
  let j : Fin (Module.finrank ℝ S + 1) := ⟨q,Nat.lt_succ_of_le dimension⟩
  have priced := buy j b Ω K Δ hΔ Δone op convex inside μ cG G₀ F₀ E₀ G frame strength geo c hc
    d hd fit χ bχ Cχ cut supp m p L w t Y k hk
  have covered : fee j ≤ ∑ i, fee i := Finset.single_le_sum (fun i _ => feeNN i) (Finset.mem_univ j)
  have rectNN : 0 ≤ rectangle := Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))) (apply_nonneg _ _)
  have preNN : 0 ≤ ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖ := by
    have nonnegχ := cut.budget.2.1
    have wide : 0 ≤ max 1 (d/(bχ:ℝ)) := zero_le_one.trans (le_max_left _ _)
    positivity
  apply priced.trans
  apply mul_le_mul_of_nonneg_right _ rectNN
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg t)
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (mul_nonneg hΔ hd.le) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left covered preNN

#print axioms exists_physicalHermite_geometry_normal_row_variation_price_all_ranks

/-- The same compact chart menu pays for the physical projection at each
observation and for its metric right inverse at the center. The fee is
chosen before the observing chart, affine coordinates and normal dimension. -/
theorem exists_physicalHermite_metric_menu_normal_row_variation_price
    {H : Type*} [Fintype H] (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (Rrows R_B : ℝ) (N : ℕ) (first : 1 ≤ N) (U samples : H → Set X)
    (opened : ∀ h, IsOpen (U h)) (compact : ∀ h, IsCompact (samples h))
    (body : ∀ h, samples h ⊆ U h) (met : H → X → S ≃L[ℝ] StrongDual ℝ S)
    (smooth : ∀ h, ContDiffOn ℝ ∞ (fun x => (met h x).toContinuousLinearMap) (U h))
    (positive : ∀ h z, z ∈ U h → ∀ v : S, v ≠ 0 → 0 < met h z v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (h : H) (origin : X) (s b : Width) (Ω K : Set X)
      (chosen : X → S ≃L[ℝ] StrongDual ℝ S) (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      (b:ℝ)*(s:ℝ) ≤ 1 → IsOpen Ω → Convex ℝ K → K ⊆ Ω →
      MapsTo (fun z => origin+(s:ℝ) • z) Ω (U h) →
      MapsTo (fun z => origin+(s:ℝ) • z) K (samples h) →
      EqOn (fun z => (chosen z).toContinuousLinearMap)
        (fun z => (met h (origin+(s:ℝ) • z)).toContinuousLinearMap) Ω →
      ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : X → Y₀)
        (frame : X → E q →L[ℝ] Y₀) (strength : X → E q →L[ℝ] E q),
      PhysicalSourceRowGeometry tensor μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b:ℝ) →
      ∀ (χ : X → ℝ) (bχ : Width) (Cχ : ℝ), ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap X ℝ) (L : StrongDual ℝ S) (w : ℕ),
        let B := physicalMaterialShapeRow tensor μ G frame strength
        let P := fun z => metricKernelProjection (chosen z) (B z)
        let R₀ := metricRowRightInverse (chosen c) (B c)
        let x := fun Y : X => c + d • Y
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2 * SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (t : S) (Y : X) (k : ℕ), k ≤ N →
          ‖Y‖^w * ‖iteratedFDeriv ℝ k (fun Z =>
            χ (x Z) * ((m/d) * (p Z * L ((P (x Z)-P c) (R₀ ((B (x Z)-B c) (P (x Z) t))))))) Y‖ ≤
            ((max 1 (d/(bχ:ℝ)))^N * Cχ) * |m| * ‖L‖ * C * (Δ*d/(b:ℝ)^2) * ‖t‖ * rectangle := by
  classical
  choose rowCost rowNN geometry using fun j : Fin (Module.finrank ℝ S + 1) =>
    exists_physicalHermite_geometry_row_cost (q := j.val) tensor Rrows R_B N
  let MB := ∑ i, rowCost i
  have hMB : 0 ≤ MB := Finset.sum_nonneg fun i _ => rowNN i
  choose projectionCost projNN field using fun j : Fin (Module.finrank ℝ S + 1) =>
    exists_compact_metric_menu_projection_jet_price (W := E j.val)
      R_B MB N U samples opened compact body met smooth positive
  let MP := ∑ i, projectionCost i
  have hP : 0 ≤ MP := Finset.sum_nonneg fun i _ => projNN i
  let cap := (1+MP)*max 0 R_B
  have capNN : 0 ≤ cap := mul_nonneg (add_nonneg zero_le_one hP) (le_max_left _ _)
  refine ⟨((2:ℝ)^N)^4 * cap * MP^2 * MB, by positivity, ?_⟩
  intro q h origin s b Ω K chosen Δ hΔ Δone scale op convex inside maps reached same μ cG G₀ F₀ E₀
    G frame strength geo c hc d hd fit χ bχ Cχ cut supp m p L w B P R₀ x rectangle t Y k hk
  have dimension : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) ≤ Module.finrank ℝ S :=
    LinearMap.finrank_le_finrank_of_surjective (f := (B c).toLinearMap) (geo.onto c (inside hc))
  rw [finrank_euclideanSpace_fin] at dimension
  let j : Fin (Module.finrank ℝ S + 1) := ⟨q,Nat.lt_succ_of_le dimension⟩
  obtain ⟨bill,sections⟩ := geometry j b Ω K Δ hΔ op inside μ cG G₀ F₀ E₀ G frame strength geo
  have rowCover : rowCost j ≤ MB := Finset.single_le_sum (fun i _ => rowNN i) (Finset.mem_univ j)
  have localBill (l : ℕ) (hp : 1 ≤ l) (hl : l ≤ N) (z : X) (hz : z ∈ K) :
      (b:ℝ)^l * ‖iteratedFDeriv ℝ l B z‖ ≤ MB*Δ :=
    (bill l hp hl z hz).trans (mul_le_mul_of_nonneg_right rowCover hΔ)
  have projected := field j h origin s b Ω K chosen B scale op inside maps reached same geo.onto geo.rowSmooth
    (fun l hp hl z hz => (localBill l hp hl z hz).trans (mul_le_of_le_one_right hMB Δone)) sections
  have projCover : projectionCost j ≤ MP := Finset.single_le_sum (fun i _ => projNN i) (Finset.mem_univ j)
  exact physicalHermite_geometry_cut_price_from_projection chosen B c op convex inside hc b bχ
    first hd fit hMB hΔ geo.rowSmooth localBill (projected.increase projCover) (sections c hc)
    χ cut supp m p L w t Y k hk

#print axioms exists_physicalHermite_metric_menu_normal_row_variation_price

end VaryingNormalDimension

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
