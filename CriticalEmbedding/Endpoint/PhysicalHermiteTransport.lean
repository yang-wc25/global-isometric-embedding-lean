import CriticalEmbedding.Endpoint.PrimaryGaussianTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The finite primary curl in the original Gaussian polynomial coordinates

Only the creation operators are rotated. Their words are polynomials in the
original real Cartesian variables. The inverse is a polynomial in the
original curl with a finite list of scalar poles. Eigenvectors do not enter
the expression that is to be differentiated in the material parameters.
-/
noncomputable section
open MvPolynomial Set Filter
open scoped Matrix BigOperators ComplexOrder ComplexConjugate Topology
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private abbrev P (ι : Type*) := MvPolynomial ι ℂ

/-- One Cartesian creation operator, on the original polynomial variables. -/
def cartesianCreator (j : ι) : Module.End ℂ (P ι) where
  toFun := polynomialCreation j
  map_add' f g := by simp only [polynomialCreation, map_add, mul_add]; ring
  map_smul' r f := by simp only [polynomialCreation, smul_eq_C_mul, pderiv_C_mul]; ring

/-- The unitary creation direction has its coefficients on the operators,
with no change of the polynomial argument. -/
def creationRow (v : ι → ℂ) : Module.End ℂ (P ι) :=
  ∑ j, v j • cartesianCreator j

theorem creationRow_apply (v : ι → ℂ) (f : P ι) :
    creationRow v f = ∑ j, v j • polynomialCreation j f := by
  simp only [creationRow, LinearMap.sum_apply, LinearMap.smul_apply] <;> rfl

private theorem coordinate_commutator (i j : ι) (f : P ι) :
    pderiv i (polynomialCreation j f) =
      polynomialCreation j (pderiv i f) + (if i = j then f else 0) := by
  rw [pderiv_polynomialCreation, add_comm]

private theorem creators_commute (i j : ι) (f : P ι) :
    polynomialCreation i (polynomialCreation j f) =
    polynomialCreation j (polynomialCreation i f) := by
  by_cases eq : i=j
  · subst j; rfl
  · simp only [polynomialCreation, map_sub, pderiv_mul, pderiv_X_of_ne eq,
      pderiv_X_of_ne (Ne.symm eq), zero_mul, add_zero, zero_add, pderiv_comm i j]
    ring

private theorem normal_order_commutator (i j t : ι) (f : P ι) :
    polynomialCreation j (pderiv i (polynomialCreation t f)) =
      polynomialCreation t (polynomialCreation j (pderiv i f)) +
        (if i=t then polynomialCreation j f else 0) := by
  change cartesianCreator j (pderiv i (polynomialCreation t f)) = _
  rw [coordinate_commutator,map_add]
  have flip : cartesianCreator j (polynomialCreation t (pderiv i f)) =
      polynomialCreation t (polynomialCreation j (pderiv i f)) := creators_commute j t _
  rw [flip]
  by_cases eq : i=t <;> simp [eq,cartesianCreator]

/-- Number operator with its vacuum trace and full non-diagonal matrix.
All partial derivatives here are still the ambient real-coordinate
polynomial derivatives, complexified. -/
def shiftedNumber (K : Matrix ι ι ℂ) : Module.End ℂ (P ι) :=
  K.trace • LinearMap.id + ∑ i, ∑ j, K i j • ((cartesianCreator j).comp (pderiv i).toLinearMap)

theorem shiftedNumber_apply (K : Matrix ι ι ℂ) (f : P ι) :
    shiftedNumber K f = K.trace • f + ∑ i, ∑ j, K i j • polynomialCreation j (pderiv i f) := by
  simp only [shiftedNumber, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sum_apply, LinearMap.comp_apply] <;> rfl

private theorem creator_distributes (t : ι) (K : Matrix ι ι ℂ) (f : P ι) :
    polynomialCreation t (shiftedNumber K f) =
      K.trace • polynomialCreation t f +
        ∑ i, ∑ j, K i j • polynomialCreation t (polynomialCreation j (pderiv i f)) := by
  change cartesianCreator t (shiftedNumber K f) = _
  rw [shiftedNumber_apply]
  simp only [map_add, map_smul, map_sum] <;> rfl

theorem shiftedNumber_create (K : Matrix ι ι ℂ) (t : ι) (f : P ι) :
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

theorem shiftedNumber_create_row (K : Matrix ι ι ℂ) (v : ι → ℂ) (f : P ι) :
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

theorem shiftedNumber_vacuum (K : Matrix ι ι ℂ) :
    shiftedNumber K (1 : P ι) = K.trace • 1 := by
  simp [shiftedNumber_apply, pderiv_one, polynomialCreation]

/-- The actual non-diagonal Gaussian differential operator, with its
complex scalar and its sign inherited from the two physical rows. -/
def physicalRowCurl (m : ℝ) (U : Matrix ι (Fin 2) ℂ) : Module.End ℂ (P ι) :=
  (gaussianPolynomialDerivative m (U.col 1)).comp (gaussianPolynomialAdjoint m (U.col 0)) -
    (gaussianPolynomialDerivative m (U.col 0)).comp (gaussianPolynomialAdjoint m (U.col 1))

theorem physicalRowCurl_shiftedNumber (m : ℝ) (hm : 0 ≤ m) (U : Matrix ι (Fin 2) ℂ) (f : P ι) :
    physicalRowCurl m U f = (Complex.I*(m:ℂ)) • shiftedNumber (twoColumnOperator U) f := by
  change gaussianPolynomialDerivative m (U.col 1) (gaussianPolynomialAdjoint m (U.col 0) f) -
    gaussianPolynomialDerivative m (U.col 0) (gaussianPolynomialAdjoint m (U.col 1) f) = _
  rw [gaussianPolynomial_curl_trace m hm,polynomialCurlMatrix_eq_twoColumnOperator,
    shiftedNumber_apply]
  simp only [smul_eq_C_mul, Matrix.trace] <;> rfl

/-- The list records successive creations in the supplied unitary row basis. -/
def creationWord (rows : Matrix ι ι ℂ) : List ι → P ι
  | [] => 1
  | t::w => creationRow (rows t) (creationWord rows w)

def wordEnergy (e : ι → ℂ) : List ι → ℂ
  | [] => ∑ i, e i
  | t::w => e t + wordEnergy e w

private def wordOccupations : List ι → ι → ℕ
  | [] => 0
  | t::w => Pi.single t 1 + wordOccupations w

private theorem occupations_size (w : List ι) : (∑ i, wordOccupations w i) = w.length := by
  induction w with
  | nil => simp [wordOccupations]
  | cons t w ih =>
    simp [wordOccupations, Pi.single_apply, Finset.sum_add_distrib, ih, Nat.add_comm]

private theorem wordEnergy_eq (e : ι → ℂ) (w : List ι) :
    wordEnergy e w = ∑ i, e i*((wordOccupations w i : ℂ)+1) := by
  induction w with
  | nil => simp [wordEnergy, wordOccupations]
  | cons t w ih =>
    rw [wordEnergy,ih]
    have term (i : ι) : e i*((wordOccupations (t::w) i : ℂ)+1) =
        (if i=t then e i else 0)+e i*((wordOccupations w i : ℂ)+1) := by
      by_cases h : i=t
      · subst i; simp [wordOccupations,Pi.single_apply,mul_add] <;> ring
      · simp [wordOccupations,Pi.single_apply,h,Ne.symm h]
    simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem creationWord_eigen (K rows : Matrix ι ι ℂ) (e : ι → ℂ)
    (traceEq : K.trace = ∑ i,e i) (eig : ∀ t, rows t ᵥ* K = e t • rows t) (w : List ι) :
    shiftedNumber K (creationWord rows w) = wordEnergy e w • creationWord rows w := by
  induction w with
  | nil => rw [creationWord,wordEnergy,shiftedNumber_vacuum,traceEq]
  | cons t w ih =>
    rw [creationWord,shiftedNumber_create_row,ih,map_smul,eig]
    have hrow (p : P ι) : creationRow (e t • rows t) p = e t • creationRow (rows t) p := by
      simp only [creationRow_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
    rw [hrow,wordEnergy,add_smul,add_comm]

/-- Span of real-coordinate polynomials that can be reached by words
in the designated creation system, with their total length cut off. -/
def wordSpan (rows : Matrix ι ι ℂ) (D : ℕ) : Submodule ℂ (P ι) :=
  Submodule.span ℂ {f | ∃ w : List ι, w.length ≤ D ∧ creationWord rows w = f}

private theorem word_mem (rows : Matrix ι ι ℂ) (D : ℕ) (w : List ι) (hw : w.length ≤ D) :
    creationWord rows w ∈ wordSpan rows D := Submodule.subset_span ⟨w,hw,rfl⟩

private theorem wordSpan_mono (rows : Matrix ι ι ℂ) {d e : ℕ} (h : d ≤ e) :
    wordSpan rows d ≤ wordSpan rows e := by
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w,hw.trans h,rfl⟩

theorem creationRow_mem_wordSpan (rows : Matrix ι ι ℂ) (d : ℕ) (t : ι) {f : P ι}
    (hf : f ∈ wordSpan rows d) : creationRow (rows t) f ∈ wordSpan rows (d+1) := by
  apply (show wordSpan rows d ≤ (wordSpan rows (d+1)).comap (creationRow (rows t)) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  exact word_mem rows (d+1) (t::w) (by simp; omega)

private theorem recombine_row (back rows : Matrix ι ι ℂ) (h : back*rows=1) (i : ι) (f : P ι) :
    polynomialCreation i f = ∑ t, back i t • creationRow (rows t) f := by
  simp only [creationRow_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hsum (j : ι) : (∑ t,back i t*rows t j) = if i=j then 1 else 0 := by
    change (back*rows) i j = _
    simp [h,Matrix.one_apply]
  simp [hsum,ite_smul]

theorem cartesian_mem_wordSpan (back rows : Matrix ι ι ℂ) (h : back*rows=1) (d : ℕ) (i : ι)
    {f : P ι} (hf : f ∈ wordSpan rows d) :
    polynomialCreation i f ∈ wordSpan rows (d+1) := by
  rw [recombine_row back rows h]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (creationRow_mem_wordSpan rows d t hf)

private theorem sum_update_succ (a : ι → ℕ) (i : ι) (n : ℕ) :
    (∑ j, Function.update a i (n+1) j) = (∑ j, Function.update a i n j)+1 := by
  classical
  have h (j : ι) : Function.update a i (n+1) j =
      Function.update a i n j + (if j=i then 1 else 0) := by
    by_cases hji : j=i
    · subst j; simp
    · simp [Function.update_apply,hji,Ne.symm hji]
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem use_tensor_mode (d : ℕ) (a : ι → ℕ) (ha : (∑ i, a i) ≤ d) :
    tensorHermiteMode a ∈ restrictTotalDegree ι ℂ d := by
  rw [← tensorHermiteMode_span_totalDegree]
  exact Submodule.subset_span ⟨a,ha,rfl⟩

private theorem tensor_vacuum : tensorHermiteMode (fun _ : ι => 0) = 1 := by
  simp [tensorHermiteMode,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero]

theorem tensorMode_mem_wordSpan (back rows : Matrix ι ι ℂ) (invert : back*rows=1)
    (d : ℕ) (a : ι → ℕ) (ha : (∑ i, a i) ≤ d) : tensorHermiteMode a ∈ wordSpan rows d := by
  classical
  induction d generalizing a with
  | zero =>
    have all (i : ι) : a i = 0 := by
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
    have recover : Function.update a i (n+1) = a := by rw [← hn,Function.update_eq_self]
    have count := sum_update_succ a i n
    rw [recover] at count
    have ht : (∑ j, a' j) ≤ d := by dsimp only [a']; omega
    have raised := cartesian_mem_wordSpan back rows invert d i (ih a' ht)
    change polynomialCreation i (tensorHermiteMode (Function.update a i n)) ∈ _ at raised
    rw [polynomialCreation_tensorHermiteMode, recover, ← smul_eq_C_mul] at raised
    have unit : hermiteStepCoeff n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((wordSpan rows (d+1)).smul_mem_iff unit).1 raised

theorem cartesian_mem_higher_degree (d : ℕ) (i : ι) {f : P ι} (hf : f ∈ restrictTotalDegree ι ℂ d) :
    polynomialCreation i f ∈ restrictTotalDegree ι ℂ (d+1) := by
  apply (show restrictTotalDegree ι ℂ d ≤
    (restrictTotalDegree ι ℂ (d+1)).comap (cartesianCreator i) from ?_) hf
  rw [← tensorHermiteMode_span_totalDegree]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  change polynomialCreation i (tensorHermiteMode a) ∈ _
  have raise := polynomialCreation_tensorHermiteMode i a (a i)
  rw [Function.update_eq_self] at raise
  rw [raise,← smul_eq_C_mul]
  apply Submodule.smul_mem
  apply use_tensor_mode
  have h := sum_update_succ a i (a i)
  rw [Function.update_eq_self] at h
  rw [h]
  exact Nat.add_le_add_right ha 1

private theorem word_degree (rows : Matrix ι ι ℂ) (w : List ι) :
    creationWord rows w ∈ restrictTotalDegree ι ℂ w.length := by
  induction w with
  | nil => exact (mem_restrictTotalDegree _).2 (by simp [creationWord])
  | cons t w ih =>
    rw [creationWord,creationRow_apply,List.length_cons]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (cartesian_mem_higher_degree _ j ih)

/-- A unitary change of creators spans exactly the same finite
polynomial space. The ring variables in this equality never change. -/
theorem wordSpan_eq_degree (back rows : Matrix ι ι ℂ) (invert : back*rows=1) (d : ℕ) :
    wordSpan rows d = restrictTotalDegree ι ℂ d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact (mem_restrictTotalDegree _).2 (((mem_restrictTotalDegree _).1 (word_degree rows w)).trans hw)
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

private theorem physicalEigenframe (U : Matrix ι (Fin 2) ℂ) :
    let K := twoColumnOperator U
    let hK := twoColumnOperator_isHermitian U
    let V : Matrix ι ι ℂ := hK.eigenvectorUnitary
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
  have hj := congrArg (fun A : Matrix ι ι ℂ => A t j) rows
  simpa only [Matrix.mul_apply,Matrix.diagonal_apply,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul] using hj

/-- The entire finite cutoff is invariant under the original, generally
non-diagonal, physical curl. It acts diagonally on the words even though
those are polynomials in the original whitened coordinates. -/
theorem physicalRowCurl_cut (m : ℝ) (hm : 0 ≤ m) (U : Matrix ι (Fin 2) ℂ) (D : ℕ) :
    ∀ f ∈ restrictTotalDegree ι ℂ D, physicalRowCurl m U f ∈ restrictTotalDegree ι ℂ D := by
  intro f hf
  let V : Matrix ι ι ℂ := (twoColumnOperator_isHermitian U).eigenvectorUnitary
  obtain ⟨back,htrace,eig⟩ := physicalEigenframe U
  have hspace := wordSpan_eq_degree V Vᴴ back D
  rw [← hspace] at hf ⊢
  apply (show wordSpan Vᴴ D ≤ (wordSpan Vᴴ D).comap (physicalRowCurl m U) from ?_) hf
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  change physicalRowCurl m U (creationWord Vᴴ w) ∈ _
  rw [physicalRowCurl_shiftedNumber _ hm,creationWord_eigen _ _ _ htrace eig,smul_smul]
  exact Submodule.smul_mem _ _ (word_mem Vᴴ D w hw)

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
def originalCurlInverse (D : ℕ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) : Module.End ℂ (P ι) :=
  inverseAtPoles (physicalRowCurl m U) (branchPoles (D+Fintype.card ι) m
    (spectralPlus (gramCross U) (gramDet U)) (spectralMinus (gramCross U) (gramDet U)))

theorem originalCurlInverse_spec (D : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix ι (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) :
    let p := spectralPlus (gramCross U) (gramDet U)
    let q := spectralMinus (gramCross U) (gramDet U)
    (∀ u ≤ D+Fintype.card ι, ∀ v ≤ D+Fintype.card ι, ((u : ℝ)+1)*p+((v : ℝ)+1)*q ≠ 0) →
    ∀ f ∈ restrictTotalDegree ι ℂ D,
      originalCurlInverse D m U f ∈ restrictTotalDegree ι ℂ D ∧
        physicalRowCurl m U (originalCurlInverse D m U f) = f := by
  intro p q floor f hf
  let V : Matrix ι ι ℂ := (twoColumnOperator_isHermitian U).eigenvectorUnitary
  let eigen := fun i => ((twoColumnOperator_isHermitian U).eigenvalues i : ℂ)
  let T := physicalRowCurl m U
  let poles := branchPoles (D+Fintype.card ι) m p q
  obtain ⟨back,htrace,eig⟩ := physicalEigenframe U
  refine ⟨inverseAtPoles_preserves T _ (physicalRowCurl_cut m hm.le U D) poles hf, ?_⟩
  have vanish : restrictTotalDegree ι ℂ D ≤ (afterPoles T poles).ker := by
    rw [← wordSpan_eq_degree V Vᴴ back D]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,v,hv,values⟩ := shifted_occupation_eq U hG D (wordOccupations w)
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
  simpa only [hzero, add_zero] using inverseAtPoles_add_error T poles f

theorem gaussian_adjoint_mem (D : ℕ) (m : ℝ) (a : ι → ℂ)
    {f : P ι} (hf : f ∈ restrictTotalDegree ι ℂ D) :
    gaussianPolynomialAdjoint m a f ∈ restrictTotalDegree ι ℂ (D+1) := by
  change (Real.sqrt (2*m):ℂ) • (∑ i,C (conj (a i))*polynomialCreation i f) ∈ _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (cartesian_mem_higher_degree D i hf)

theorem gaussian_derivative_mem (D : ℕ) (m : ℝ) (a : ι → ℂ)
    {f : P ι} (hf : f ∈ restrictTotalDegree ι ℂ (D+1)) :
    gaussianPolynomialDerivative m a f ∈ restrictTotalDegree ι ℂ D := by
  let T := gaussianPolynomialDerivative m a
  apply (show restrictTotalDegree ι ℂ (D+1) ≤ (restrictTotalDegree ι ℂ D).comap T from ?_) hf
  rw [← tensorHermiteMode_span_totalDegree]
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl⟩
  change (Real.sqrt (2*m):ℂ) • (∑ i,C (a i)*pderiv i (tensorHermiteMode b)) ∈ _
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
    change (∑ i,b i) ≤ D+1 at hb
    omega

section Parameters
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
open scoped ContDiff

/-- Coefficientwise differentiability in the fixed Cartesian monomials;
the parameter may include the center, the angular chart, and shape data. -/
def SmoothCoefficientsOn (Ω : Set Z) (f : Z → P ι) : Prop :=
  ∀ e, ContDiffOn ℝ ∞ (fun z => (f z).coeff e) Ω

namespace SmoothCoefficientsOn
variable {f g : Z → P ι}

theorem const (p : P ι) : SmoothCoefficientsOn Ω (fun _ => p) :=
  fun _ => contDiffOn_const

theorem add (hf : SmoothCoefficientsOn Ω f) (hg : SmoothCoefficientsOn Ω g) :
    SmoothCoefficientsOn Ω (fun z => f z+g z) := by
  intro e
  simpa only [coeff_add] using (hf e).add (hg e)

theorem sub (hf : SmoothCoefficientsOn Ω f) (hg : SmoothCoefficientsOn Ω g) :
    SmoothCoefficientsOn Ω (fun z => f z-g z) := by
  intro e
  simpa only [coeff_sub] using (hf e).sub (hg e)

theorem scale {c : Z → ℂ} (hc : ContDiffOn ℝ ∞ c Ω) (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => c z • f z) := by
  intro e
  simpa only [smul_eq_C_mul,coeff_C_mul] using hc.mul (hf e)

theorem sum {κ : Type*} (s : Finset κ) (p : κ → Z → P ι) (h : ∀ i ∈ s, SmoothCoefficientsOn Ω (p i)) :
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
  | zero => simpa only [pow_zero] using (const (Ω:=Ω) (1:P ι))
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem partialDerivative (hf : SmoothCoefficientsOn Ω f) (i : ι) :
    SmoothCoefficientsOn Ω (fun z => pderiv i (f z)) := by
  intro e
  simpa only [coeff_pderiv] using (hf (e+Finsupp.single i 1)).mul
    (contDiffOn_const (c:=((e i:ℂ)+1)))

theorem creation (hf : SmoothCoefficientsOn Ω f) (i : ι) :
    SmoothCoefficientsOn Ω (fun z => polynomialCreation i (f z)) :=
  ((const (X i : P ι)).mul hf).sub (hf.partialDerivative i)

theorem gaussianDerivative (m : ℝ) {a : Z → ι → ℂ} (ha : ∀ i,ContDiffOn ℝ ∞ (fun z => a z i) Ω)
    (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => gaussianPolynomialDerivative m (a z) (f z)) := by
  apply scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (a z i)*pderiv i (f z))
  apply sum
  intro i _
  simpa only [smul_eq_C_mul] using scale (ha i) (hf.partialDerivative i)

theorem gaussianAdjoint (m : ℝ) {a : Z → ι → ℂ} (ha : ∀ i,ContDiffOn ℝ ∞ (fun z => a z i) Ω)
    (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => gaussianPolynomialAdjoint m (a z) (f z)) := by
  apply scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (conj (a z i))*polynomialCreation i (f z))
  apply sum
  intro i _
  simpa only [smul_eq_C_mul] using scale (Complex.conjCLE.contDiff.comp_contDiffOn (ha i)) (hf.creation i)

theorem physicalCurl (m : ℝ) {U : Z → Matrix ι (Fin 2) ℂ}
    (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω) (hf : SmoothCoefficientsOn Ω f) :
    SmoothCoefficientsOn Ω (fun z => physicalRowCurl m (U z) (f z)) :=
  (gaussianDerivative m (fun i => matrix i 1) (gaussianAdjoint m (fun i => matrix i 0) hf)).sub
    (gaussianDerivative m (fun i => matrix i 0) (gaussianAdjoint m (fun i => matrix i 1) hf))

theorem inverseOnList {T : Z → Module.End ℂ (P ι)}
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

theorem primitive {T : Z → Module.End ℂ (P ι)} {u : Z → P ι}
    (acts : ∀ f, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω (fun z => T z (f z)))
    (hu : SmoothCoefficientsOn Ω u) (hf : SmoothCoefficientsOn Ω f) (N k : ℕ) :
    SmoothCoefficientsOn Ω (fun z => slicePrimitive (T z) (u z) N k (f z)) := by
  induction N generalizing k f with
  | zero => exact const 0
  | succ N ih =>
    exact scale contDiffOn_const (((hu.pow (k+1)).mul hf).sub (ih (k:=k+1) (f:=fun z => T z (f z)) (acts _ hf)))

end SmoothCoefficientsOn

private theorem gram_entry_smooth {U : Z → Matrix ι (Fin 2) ℂ}
    (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun z => U z i j) Ω) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => twoColumnGram (U z) j k) Ω := by
  change ContDiffOn ℝ ∞ (fun z => ∑ i,conj (U z i j)*U z i k) Ω
  exact ContDiffOn.sum (fun i _ => (Complex.conjCLE.contDiff.comp_contDiffOn (matrix i j)).mul (matrix i k))

theorem physical_branches_smooth {U : Z → Matrix ι (Fin 2) ℂ}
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
theorem originalCurlInverse_smooth (D : ℕ) (m : ℝ) (hm : 0 < m)
    {U : Z → Matrix ι (Fin 2) ℂ} (matrix : ∀ i j, ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (positive : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    let K := D+Fintype.card ι
    (∀ z ∈ Ω,∀ u ≤ K,∀ v ≤ K,((u:ℝ)+1)*p z+((v:ℝ)+1)*q z ≠ 0) →
    ∀ f, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω (fun z => originalCurlInverse D m (U z) (f z)) := by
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
def cartesianPrimitive (D : ℕ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ)
    (L : Matrix (Fin 2) ι ℂ) (f g : P ι) : P ι :=
  let r := gaussianPolynomialDerivative m (U.col 0)
  let s := gaussianPolynomialDerivative m (U.col 1)
  let A := slicePrimitive r (sliceCoordinate m L 0) (D+1) 0 f
  A+slicePrimitive s (sliceCoordinate m L 1) (D+1) 0 (g-s A)

theorem cartesianPrimitive_spec (D : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix ι (Fin 2) ℂ)
    (L : Matrix (Fin 2) ι ℂ) (dual : L*U=1) (f g : P ι)
    (df : f.totalDegree ≤ D) (dg : g.totalDegree ≤ D)
    (closed : gaussianPolynomialDerivative m (U.col 0) g =
      gaussianPolynomialDerivative m (U.col 1) f) :
    let A := cartesianPrimitive D m U L f g
    A.totalDegree ≤ D+1 ∧ gaussianPolynomialDerivative m (U.col 0) A = f ∧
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
  let A := slicePrimitive (gaussianPolynomialDerivative m r) u (D+1) 0 f
  have hA : gaussianPolynomialDerivative m r A = f := by
    simpa [A] using directional_slice m r hr D 0 f df
  have dA : A.totalDegree ≤ D+1 := by
    simpa [A,Nat.add_comm] using slice_degree m r u (sliceCoordinate_degree m L 0) (D+1) 0 f D df
  let b := g-gaussianPolynomialDerivative m s A
  have zero : gaussianPolynomialDerivative m r b = 0 := by
    dsimp only [b]
    rw [map_sub,gaussianPolynomialDerivative_commute m r s A,hA,closed,sub_self]
  have db : b.totalDegree ≤ D := (mem_restrictTotalDegree _).1 (Submodule.sub_mem _
    ((mem_restrictTotalDegree _).2 dg) (gaussian_derivative_mem D m s ((mem_restrictTotalDegree _).2 dA)))
  let B := slicePrimitive (gaussianPolynomialDerivative m s) v (D+1) 0 b
  have hB : gaussianPolynomialDerivative m s B=b := by
    simpa [B] using directional_slice m s hs D 0 b db
  have hBr : gaussianPolynomialDerivative m r B=0 := by
    change gaussianPolynomialDerivative m r (slicePrimitive _ v _ _ b)=0
    rw [directional_slice_commute m s r ht,zero,slice_zero]
  have dB : B.totalDegree ≤ D+1 := by
    simpa [B,Nat.add_comm] using slice_degree m s v (sliceCoordinate_degree m L 1) (D+1) 0 b D db
  change (A+B).totalDegree ≤ D+1 ∧ gaussianPolynomialDerivative m r (A+B) = _ ∧
    gaussianPolynomialDerivative m s (A+B) = _
  refine ⟨(totalDegree_add _ _).trans (max_le dA dB),by rw [map_add,hA,hBr,add_zero],?_⟩
  rw [map_add,hB]
  dsimp only [b]
  abel

/-- A fixed linear solution recipe on the two physical source
polynomials, usable as a coefficient operator in the Taylor recursion. -/
def transportPair (D : ℕ) (m : ℝ) (U : Matrix ι (Fin 2) ℂ) (g₁ g₂ : P ι) : P ι × P ι :=
  let r := U.col 0
  let s := U.col 1
  let Y := originalCurlInverse D m U (gaussianPolynomialDerivative m r g₂-gaussianPolynomialDerivative m s g₁)
  (cartesianPrimitive (D+1) m U ((twoColumnGram U)⁻¹*Uᴴ)
    (g₁+gaussianPolynomialAdjoint m r Y) (g₂+gaussianPolynomialAdjoint m s Y),Y)

theorem transportPair_spec (D : ℕ) (m : ℝ) (hm : 0 < m) (U : Matrix ι (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) :
    let p := spectralPlus (gramCross U) (gramDet U)
    let q := spectralMinus (gramCross U) (gramDet U)
    (∀ u ≤ D+Fintype.card ι, ∀ v ≤ D+Fintype.card ι, ((u:ℝ)+1)*p+((v:ℝ)+1)*q ≠ 0) →
    ∀ g₁ g₂ : P ι, g₁.totalDegree ≤ D+1 → g₂.totalDegree ≤ D+1 →
      let pair := transportPair D m U g₁ g₂
      pair.2.totalDegree ≤ D ∧ pair.1.totalDegree ≤ D+2 ∧
        gaussianPolynomialDerivative m (U.col 0) pair.1 - gaussianPolynomialAdjoint m (U.col 0) pair.2 = g₁ ∧
        gaussianPolynomialDerivative m (U.col 1) pair.1 - gaussianPolynomialAdjoint m (U.col 1) pair.2 = g₂ := by
  intro p q floor g₁ g₂ d₁ d₂ pair
  let rhs := gaussianPolynomialDerivative m (U.col 0) g₂ - gaussianPolynomialDerivative m (U.col 1) g₁
  have cut : rhs ∈ restrictTotalDegree ι ℂ D := Submodule.sub_mem _
    (gaussian_derivative_mem D m _ ((mem_restrictTotalDegree _).2 d₂))
    (gaussian_derivative_mem D m _ ((mem_restrictTotalDegree _).2 d₁))
  obtain ⟨dY,solved⟩ := originalCurlInverse_spec D m hm U hG floor rhs cut
  have closed := gaussianPolynomial_corrected_rows_compatible m (U.col 0) (U.col 1) g₁ g₂ pair.2 solved.symm
  have degree (g : P ι) (dg : g.totalDegree ≤ D+1) (j : Fin 2) :
      (g+gaussianPolynomialAdjoint m (U.col j) pair.2).totalDegree ≤ D+1 :=
    (mem_restrictTotalDegree _).1 (Submodule.add_mem _ ((mem_restrictTotalDegree _).2 dg)
      (gaussian_adjoint_mem D m (U.col j) dY))
  have detUnit : IsUnit (twoColumnGram U).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    simpa only [gramDet,hz,Complex.zero_re,lt_self_iff_false] using gramDet_pos_of_posDef U hG
  have left : ((twoColumnGram U)⁻¹*Uᴴ)*U=1 := by
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ detUnit
  obtain ⟨dA,h₁,h₂⟩ := cartesianPrimitive_spec (D+1) m hm U _ left _ _ (degree g₁ d₁ 0) (degree g₂ d₂ 1) closed
  change gaussianPolynomialDerivative m (U.col 0) pair.1 = _ at h₁
  change gaussianPolynomialDerivative m (U.col 1) pair.1 = _ at h₂
  exact ⟨(mem_restrictTotalDegree _).1 dY,dA,by rw [h₁,add_sub_cancel_right],by rw [h₂,add_sub_cancel_right]⟩

section SmoothPair
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ω : Set Z}
open scoped ContDiff

private theorem sliceCoordinate_smooth (m : ℝ) {L : Z → Matrix (Fin 2) ι ℂ}
    (hl : ∀ j i,ContDiffOn ℝ ∞ (fun z => L z j i) Ω) (j : Fin 2) :
    SmoothCoefficientsOn Ω (fun z => sliceCoordinate m (L z) j) := by
  apply SmoothCoefficientsOn.scale (contDiffOn_const (c:=(Real.sqrt (2*m):ℂ)⁻¹))
  change SmoothCoefficientsOn Ω (fun z => ∑ i,C (L z j i)*X i)
  apply SmoothCoefficientsOn.sum
  intro i _
  simpa only [smul_eq_C_mul] using SmoothCoefficientsOn.scale (hl j i) (SmoothCoefficientsOn.const (X i : P ι))

private theorem gramDual_smooth {U : Z → Matrix ι (Fin 2) ℂ}
    (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) (j : Fin 2) (i : ι) :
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
theorem transportPair_smooth (D : ℕ) (m : ℝ) (hm : 0<m)
    {U : Z → Matrix ι (Fin 2) ℂ} (matrix : ∀ i j,ContDiffOn ℝ ∞ (fun z => U z i j) Ω)
    (pos : ∀ z ∈ Ω,(twoColumnGram (U z)).PosDef) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    let K := D+Fintype.card ι
    (∀ z ∈ Ω,∀ u ≤ K,∀ v ≤ K,((u:ℝ)+1)*p z+((v:ℝ)+1)*q z ≠ 0) →
    ∀ f g : Z → P ι, SmoothCoefficientsOn Ω f → SmoothCoefficientsOn Ω g →
      SmoothCoefficientsOn Ω (fun z => (transportPair D m (U z) (f z) (g z)).1) ∧
      SmoothCoefficientsOn Ω (fun z => (transportPair D m (U z) (f z) (g z)).2) := by
  intro p q K avoid f g hf hg
  have r (t : Fin 2) (H : Z → P ι) (hH : SmoothCoefficientsOn Ω H) :=
    SmoothCoefficientsOn.gaussianDerivative m (a:= fun z => (U z).col t) (fun i => matrix i t) hH
  have s (t : Fin 2) (H : Z → P ι) (hH : SmoothCoefficientsOn Ω H) :=
    SmoothCoefficientsOn.gaussianAdjoint m (a:= fun z => (U z).col t) (fun i => matrix i t) hH
  have Y := originalCurlInverse_smooth D m hm matrix pos avoid _ ((r 0 g hg).sub (r 1 f hf))
  have hu (t : Fin 2) := sliceCoordinate_smooth m (gramDual_smooth matrix pos) t
  have A := SmoothCoefficientsOn.primitive (r 0) (hu 0) (hf.add (s 0 _ Y)) (D+2) 0
  have B := SmoothCoefficientsOn.primitive (r 1) (hu 1) ((hg.add (s 1 _ Y)).sub (r 1 _ A)) (D+2) 0
  exact ⟨A.add B,Y⟩

/-- A fixed compact normalized material menu pays all its Cartesian
coefficients before the physical center and buffer are installed.
Shrinking that same buffer by b costs exactly b⁻ᵏ at material order k. -/
theorem compact_cartesian_jet_fee {κ : Type*} [Fintype κ] (exps : κ → (ι →₀ ℕ))
    (K : Set Z) (compact : IsCompact K) (inside : K ⊆ Ω) (op : IsOpen Ω)
    (f : Z → P ι) (smooth : SmoothCoefficientsOn Ω f) (J : ℕ) :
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
  let L := GlobalEmbedding.Continuation.slowDilation (D:=Z) (b:ℝ)⁻¹ (inv_ne_zero b.property.ne')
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

/-- One finite reserve on the elected centers supplies the Cartesian
inverse at every site of the same angular neighborhood and at every
lower recursion degree. The denominator list and the polynomial recipe
are the ones used by the differentiable inverse above. -/
theorem compact_original_transport {Z : Type*} [PseudoMetricSpace Z]
    (K : Set Z) (compact : IsCompact K) (U : Z → Matrix ι (Fin 2) ℂ)
    (D : ℕ) (fee : ℝ) (paid : 0 < fee) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    (∀ z ∈ K, ContinuousAt p z) → (∀ z ∈ K, ContinuousAt q z) →
    (∀ z ∈ K,∀ u v : ℕ,fee/((u:ℝ)+1)^2 ≤ |((u:ℝ)+1)*p z+((v:ℝ)+1)*q z|) →
    ∃ radius floor : ℝ, 0<radius ∧ 0<floor ∧
      ∀ z ∈ Metric.cthickening radius K, (twoColumnGram (U z)).PosDef →
        (∀ u ≤ D+Fintype.card ι,∀ v ≤ D+Fintype.card ι,
          floor < |((u:ℝ)+1)*p z+((v:ℝ)+1)*q z|) ∧
        ∀ d ≤ D,∀ m : ℝ,0<m → ∀ f g : P ι,f.totalDegree ≤ d+1 → g.totalDegree ≤ d+1 →
          let pair := transportPair d m (U z) f g
          pair.2.totalDegree ≤ d ∧ pair.1.totalDegree ≤ d+2 ∧
          gaussianPolynomialDerivative m ((U z).col 0) pair.1 -
            gaussianPolynomialAdjoint m ((U z).col 0) pair.2 = f ∧
          gaussianPolynomialDerivative m ((U z).col 1) pair.1 -
            gaussianPolynomialAdjoint m ((U z).col 1) pair.2 = g := by
  intro p q hp hq center
  obtain ⟨radius,floor,hr,hf,reserve⟩ := compact_shifted_divisor_patch K compact p q hp hq fee paid center
    (D+Fintype.card ι)
  refine ⟨radius,floor,hr,hf,?_⟩
  intro z hz hG
  refine ⟨reserve z hz,?_⟩
  intro d hd m hm
  apply transportPair_spec d m hm (U z) hG
  intro u hu v hv eqn
  have pos := reserve z hz u (hu.trans (Nat.add_le_add_right hd _)) v (hv.trans (Nat.add_le_add_right hd _))
  rw [eqn,abs_zero] at pos
  exact (lt_asymm hf pos)

end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
