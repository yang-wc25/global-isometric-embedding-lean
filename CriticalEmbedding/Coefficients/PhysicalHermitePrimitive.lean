import CriticalEmbedding.Coefficients.PhysicalHermiteSeminorm

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Module
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096

variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n

open CriticalEmbedding.Endpoint.GaussianPrimary

section PhysicalHermitePrimitive

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate ComplexOrder

private abbrev PrimitivePolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev PrimitiveL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))

private theorem physical_polynomial_adjoint_pair
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n)
    (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (a : Fin n→ℂ) (p q : PrimitivePolynomial n) :
    inner ℂ (S (gaussianPolynomialAdjoint m a p)) (S q)=
      inner ℂ (S p) (S (gaussianPolynomialDerivative m a q)) := by
  have term (i : Fin n) :
      inner ℂ (S (polynomialCreation i p)) (S q)=inner ℂ (S p) (S (pderiv i q)) :=
    physical_hermite_creation_adjoint B S mode i p q
  change inner ℂ (S ((Real.sqrt (2*m):ℂ) •
    (∑i,C ((starRingEnd ℂ) (a i))*polynomialCreation i p))) _ =
    inner ℂ _ (S ((Real.sqrt (2*m):ℂ) • (∑i,C (a i)*pderiv i q)))
  simp only [←MvPolynomial.smul_eq_C_mul,map_smul,map_sum,inner_smul_left,
    inner_smul_right,sum_inner,inner_sum,Complex.conj_ofReal,starRingEnd_self_apply,term]

private theorem physical_polynomial_row_ccr (m:ℝ) (hm:0≤m) (a b:Fin n→ℂ) (p:PrimitivePolynomial n) :
    gaussianPolynomialDerivative m a (gaussianPolynomialAdjoint m b p)=
      gaussianPolynomialAdjoint m b (gaussianPolynomialDerivative m a p)+
        ((2*(m:ℂ))*(∑i,a i*(starRingEnd ℂ) (b i))) • p := by
  have root:(Real.sqrt (2*m):ℂ)*(Real.sqrt (2*m):ℂ)=2*(m:ℂ) := by
    rw [←pow_two,←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_mul]
    norm_num
  have move : polynomialRowAdjoint b (polynomialRowDerivative a p)=
      ∑i,∑j,C (a i*(starRingEnd ℂ) (b j))*polynomialCreation j (pderiv i p) := by
    change polynomialAdjointLinear b (∑i,C (a i)*pderiv i p)=_
    simp only [←MvPolynomial.smul_eq_C_mul,map_sum,map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i • (∑j,C ((starRingEnd ℂ) (b j))*polynomialCreation j (pderiv i p))=_
    simp only [←MvPolynomial.smul_eq_C_mul,Finset.smul_sum,smul_smul]
  simp only [gaussianPolynomialDerivative,gaussianPolynomialAdjoint,
    LinearMap.smul_apply,map_smul,smul_smul,root]
  change (2*(m:ℂ)) • polynomialRowDerivative a (polynomialRowAdjoint b p)=
    (2*(m:ℂ)) • polynomialRowAdjoint b (polynomialRowDerivative a p)+_
  rw [polynomialRowDerivative_adjoint,move,smul_add,←MvPolynomial.smul_eq_C_mul,smul_smul,add_comm]

/-- In the physical Lebesgue inner product the closedness of the two original rows
turns every mixed creation term into a squared norm. The remaining term uses the
original columns and their actual conjugates. -/
private theorem physical_closed_gram_identity
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0≤m) (U : Matrix (Fin n) (Fin 2) ℂ) (F : Fin 2→PrimitivePolynomial n)
    (closed : ∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=
      gaussianPolynomialDerivative m (U.col j) (F i)) :
    ‖S (∑i,gaussianPolynomialAdjoint m (U.col i) (F i))‖^2 =
      (∑i,∑j,‖S (gaussianPolynomialDerivative m (U.col j) (F i))‖^2) +
      2*m*∑l,‖∑i,(starRingEnd ℂ (U l i)) • S (F i)‖^2 := by
  classical
  let a:=fun i:Fin 2↦gaussianPolynomialAdjoint m (U.col i)
  let d:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let v:=fun l:Fin n↦∑i:Fin 2,(starRingEnd ℂ (U l i)) • S (F i)
  have pair (i j:Fin 2) :
      inner ℂ (S (a i (F i))) (S (a j (F j))) =
        (‖S (d j (F i))‖^2:ℝ) +
          (2*(m:ℂ)) * ∑l,U l i*starRingEnd ℂ (U l j)*inner ℂ (S (F i)) (S (F j)) := by
    rw [physical_polynomial_adjoint_pair B S mode m (U.col i) _ _,
      physical_polynomial_row_ccr m hm,map_add,map_smul,inner_add_right,inner_smul_right]
    have commute := congrArg (starRingEnd ℂ)
      (physical_polynomial_adjoint_pair B S mode m (U.col j) (d i (F j)) (F i))
    simp only [inner_conj_symm] at commute
    rw [commute,closed i j,inner_self_eq_norm_sq_to_K]
    simp only [d,Matrix.col_apply,Finset.sum_mul,mul_assoc,Complex.ofReal_pow] <;> rfl
  have gram (l:Fin n) : ∑i:Fin 2,∑j:Fin 2,
      U l i * starRingEnd ℂ (U l j) * inner ℂ (S (F i)) (S (F j)) = inner ℂ (v l) (v l) := by
    unfold v
    rw [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,mul_assoc,mul_left_comm,mul_comm]
  let P:=S (∑i,a i (F i))
  have expand : inner ℂ P P =
      (∑i:Fin 2,∑j:Fin 2,((‖S (d j (F i))‖^2:ℝ):ℂ))+
        (2*(m:ℂ))*(∑l:Fin n,inner ℂ (v l) (v l)) := by
    let term:=fun i j:Fin 2↦fun l:Fin n↦U l i*starRingEnd ℂ (U l j)*inner ℂ (S (F i)) (S (F j))
    have permute:(∑i:Fin 2,∑j:Fin 2,∑l:Fin n,term i j l)=∑l:Fin n,inner ℂ (v l) (v l) := by
      calc
        _=∑i:Fin 2,∑l:Fin n,∑j:Fin 2,term i j l:=Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _=∑l:Fin n,∑i:Fin 2,∑j:Fin 2,term i j l:=Finset.sum_comm
        _=_:=Finset.sum_congr rfl fun l _ ↦ gram l
    simp only [P,map_sum]
    rw [sum_inner]
    simp only [inner_sum,pair,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [←permute]
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow] using! expand


def ordinaryPrimitiveGramPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  (1 + ∑ i : Fin 2, ∑ l : Fin n, ‖(((twoColumnGram U)⁻¹*Uᴴ) i l)‖)/Real.sqrt (2*m)

private theorem physical_closed_gram_bound_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0<m) (U : Matrix (Fin n) (Fin 2) ℂ) (gram : (twoColumnGram U).PosDef) :
    ∃ K:ℝ,K=ordinaryPrimitiveGramPrice m U ∧ 0<K ∧ ∀ F:Fin 2→PrimitivePolynomial n,
      (∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=gaussianPolynomialDerivative m (U.col j) (F i)) →
      ∀i,‖S (F i)‖≤K*‖S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))‖ := by
  classical
  let L:Matrix (Fin 2) (Fin n) ℂ:=(twoColumnGram U)⁻¹*Uᴴ
  have detUnit:IsUnit (twoColumnGram U).det := by
    apply isUnit_iff_ne_zero.mpr; intro zero
    simpa only [gramDet,zero,Complex.zero_re,lt_self_iff_false] using gramDet_pos_of_posDef U gram
  have inverse:L*U=1 := by
    dsimp only [L];rw [Matrix.mul_assoc];exact Matrix.nonsing_inv_mul _ detUnit
  let c:=Real.sqrt (2*m)
  have pos:0<c:=Real.sqrt_pos.2 (by positivity)
  have sq:c^2=2*m:=Real.sq_sqrt (by positivity)
  let L₀:=1+∑i:Fin 2,∑l:Fin n,‖L i l‖
  have positive:0<L₀:=by dsimp [L₀];positivity
  refine ⟨L₀/c,rfl,div_pos positive pos,?_⟩
  intro F closed i
  let Q:=S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))
  let v:=fun l:Fin n↦∑j:Fin 2,starRingEnd ℂ (U l j) • S (F j)
  have priced:=physical_closed_gram_identity B S mode m hm.le U F closed
  have floor (l:Fin n):‖v l‖≤‖Q‖/c := by
    apply (le_div_iff₀ pos).2
    have one:‖v l‖^2≤∑k:Fin n,‖v k‖^2 :=
      Finset.single_le_sum (fun k _↦sq_nonneg ‖v k‖) (Finset.mem_univ l)
    have many:2*m*(∑k:Fin n,‖v k‖^2)≤‖Q‖^2 := by
      rw [show ‖Q‖^2=_ from priced];apply le_add_of_nonneg_left
      exact Finset.sum_nonneg (fun _ _↦Finset.sum_nonneg (fun _ _↦sq_nonneg _))
    have prod:= (mul_le_mul_of_nonneg_left one (by positivity : 0≤2*m)).trans many
    rw [←sq,←mul_pow,mul_comm c ‖v l‖] at prod
    nlinarith [norm_nonneg Q,mul_nonneg (norm_nonneg (v l)) pos.le]
  have recover : ∑l:Fin n,starRingEnd ℂ (L i l) • v l=S (F i) := by
    simp only [v,Finset.smul_sum,smul_smul,←map_mul]
    rw [Finset.sum_comm]
    calc
      _=∑j:Fin 2,starRingEnd ℂ ((L*U) i j) • S (F j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_apply,map_sum,Finset.sum_smul]
      _=S (F i):=by rw [inverse];simp [Matrix.one_apply]
  calc
    _=‖∑l:Fin n,starRingEnd ℂ (L i l) • v l‖:=congrArg norm recover.symm
    _≤∑l:Fin n,‖starRingEnd ℂ (L i l) • v l‖:=norm_sum_le _ _
    _≤(∑l:Fin n,‖L i l‖)*(‖Q‖/c):=by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _↦by
        rw [norm_smul,RCLike.norm_conj];exact mul_le_mul_of_nonneg_left (floor l) (norm_nonneg _)
    _≤L₀*(‖Q‖/c):=by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg _) pos.le)
      exact (Finset.single_le_sum (fun j _↦Finset.sum_nonneg (fun l _↦norm_nonneg (L j l)))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    _=(L₀/c)*‖Q‖:=by ring

private theorem physical_closed_gram_bound
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0<m) (U : Matrix (Fin n) (Fin 2) ℂ) (gram : (twoColumnGram U).PosDef) :
    ∃ K:ℝ,0<K ∧ ∀ F:Fin 2→PrimitivePolynomial n,
      (∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=gaussianPolynomialDerivative m (U.col j) (F i)) →
      ∀i,‖S (F i)‖≤K*‖S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))‖ := by
  obtain ⟨K,_,hK,bound⟩ := physical_closed_gram_bound_measured B S mode m hm U gram
  exact ⟨K,hK,bound⟩


private theorem physical_end_surjective {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (A : X →ₗ[ℂ] X) (zero : ∀ x, A x = 0 → x = 0) : Function.Surjective A := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) rfl).mp
  intro x y h
  exact sub_eq_zero.mp (zero _ (by rw [map_sub,h,sub_self]))

/-- The two row antiderivatives live on the original degree cut. The cost of the
least-norm choice is fixed by the two columns before the cutoff is chosen. -/
private theorem physical_original_primitive_cut_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj:Function.Injective S)
    (mode : ∀a,S (tensorHermiteMode a)=B a) (m:ℝ) (hm:0<m)
    (U:Matrix (Fin n) (Fin 2) ℂ) (gram:(twoColumnGram U).PosDef) :
    ∃ K:ℝ,K=ordinaryPrimitiveGramPrice m U ∧ 0<K ∧ ∀«D»:ℕ,∀f:Fin 2→PrimitivePolynomial n,
      (∀i,f i∈restrictTotalDegree (Fin n) ℂ «D») →
      gaussianPolynomialDerivative m (U.col 0) (f 1)=gaussianPolynomialDerivative m (U.col 1) (f 0) →
      ∃u∈restrictTotalDegree (Fin n) ℂ («D»+1),
        (∀i,gaussianPolynomialDerivative m (U.col i) u=f i) ∧ ‖S u‖≤K*∑i,‖S (f i)‖ := by
  classical
  obtain ⟨K,formula,positive,pay⟩:=physical_closed_gram_bound_measured B S mode m hm U gram
  refine ⟨K,formula,positive,?_⟩
  intro «D»
  let cut:=restrictTotalDegree (Fin n) ℂ «D»
  haveI : FiniteDimensional ℂ cut := by
    let orders:Set (Fin n→ℕ):={a | ∑i,a i≤«D»}
    have finite:orders.Finite:=(Set.Finite.pi' (fun _:Fin n↦Set.finite_le_nat «D»)).subset
      fun a ha i↦(Finset.single_le_sum (fun j _↦Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha
    change FiniteDimensional ℂ (restrictTotalDegree (Fin n) ℂ «D»)
    rw [←tensorHermiteMode_span_totalDegree];exact Module.Finite.span_of_finite ℂ (finite.image _)
  let d:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let a:=fun i:Fin 2↦gaussianPolynomialAdjoint m (U.col i)
  let get:=fun i:Fin 2↦cut.subtype.comp (LinearMap.proj i : (Fin 2→cut)→ₗ[ℂ]cut)
  let closed:=((d 0).comp (get 1)-(d 1).comp (get 0)).ker
  let div:(Fin 2→cut)→ₗ[ℂ]PrimitivePolynomial n := ∑i:Fin 2,(a i).comp (get i)
  have div_eq (x:Fin 2→cut):div x=∑i:Fin 2,a i (x i).val := by
    simp only [div,LinearMap.sum_apply,LinearMap.comp_apply,get,LinearMap.proj_apply,Submodule.subtype_apply]
  have div_cut (x:Fin 2→cut):div x∈restrictTotalDegree (Fin n) ℂ («D»+1) := by
    rw [div_eq];exact Submodule.sum_mem _ fun i _↦gaussian_adjoint_mem «D» m _ (x i).property
  let T:Module.End ℂ closed := {
    toFun:=fun x↦⟨fun i:Fin 2↦⟨d i (div x.val),gaussian_derivative_mem «D» m _ (div_cut x.val)⟩,
      sub_eq_zero.mpr (gaussianPolynomialDerivative_commute m (U.col 0) (U.col 1) _)⟩
    map_add':=by
      intro x y;apply Subtype.ext;funext i;apply Subtype.ext
      change d i (div (x.val+y.val))=d i (div x.val)+d i (div y.val)
      rw [map_add,map_add]
    map_smul':=by
      intro c x;apply Subtype.ext;funext i;apply Subtype.ext
      change d i (div (c • x.val))=c • d i (div x.val)
      rw [map_smul,map_smul] }
  have part (x:closed) (i:Fin 2):‖S (x.val i).val‖≤K*‖S (div x.val)‖ := by
    rw [div_eq]
    apply pay (fun j:Fin 2↦(x.val j).val)
    intro s t
    have eqn:d 0 (x.val 1).val=d 1 (x.val 0).val:=sub_eq_zero.mp x.property
    fin_cases s <;> fin_cases t <;> first | rfl | exact eqn | exact eqn.symm
  have price (x:closed):‖S (div x.val)‖≤K*∑i:Fin 2,‖S ((T x).val i).val‖ := by
    let A:=S (div x.val)
    have adj:inner ℂ A A=∑i:Fin 2,inner ℂ (S (x.val i).val) (S ((T x).val i).val) := by
      calc
        inner ℂ A A = inner ℂ (∑i:Fin 2,S (a i (x.val i).val)) A := by
          apply congrArg (fun z : PrimitiveL2 n ↦ inner ℂ z A)
          change S (div x.val)=_
          rw [div_eq,map_sum]
        _=_:=by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _↦physical_polynomial_adjoint_pair B S mode m (U.col i) _ _
    have bd:‖A‖^2≤(K*‖A‖)*(∑i:Fin 2,‖S ((T x).val i).val‖) := calc
      _=(inner ℂ A A).re:= (inner_self_eq_norm_sq (𝕜:=ℂ) A).symm
      _=∑i:Fin 2,(inner ℂ (S (x.val i).val) (S ((T x).val i).val)).re:=by rw [adj,Complex.re_sum]
      _≤∑i:Fin 2,(K*‖A‖)*‖S ((T x).val i).val‖ := Finset.sum_le_sum fun i _↦
        ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (part x i) (norm_nonneg _))
      _=_:=by rw [Finset.mul_sum]
    by_cases h:‖A‖=0
    · change ‖A‖≤_;rw [h];positivity
    have pos:0<‖A‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    exact (le_of_mul_le_mul_left (show ‖A‖*‖A‖≤‖A‖*(K*∑i:Fin 2,‖S ((T x).val i).val‖) by
      rw [←sq,←mul_assoc,mul_comm ‖A‖ K]
      exact bd) pos)
  have sur : Function.Surjective T := by
    refine physical_end_surjective (X := ↥closed) T ?_
    intro x tz
    have xz:=price x
    rw [tz] at xz
    simp only [Submodule.coe_zero,Pi.zero_apply,map_zero,norm_zero,Finset.sum_const_zero,mul_zero] at xz
    apply Subtype.ext;funext i;apply Subtype.ext
    apply inj
    have component:‖S (x.val i).val‖≤0:=(part x i).trans (by
      rw [le_antisymm xz (norm_nonneg _),mul_zero])
    change S (x.val i).val = S 0
    rw [map_zero]
    exact norm_le_zero_iff.mp component
  intro f degree compat
  let f₀:closed:=⟨fun i↦⟨f i,degree i⟩,sub_eq_zero.mpr compat⟩
  obtain ⟨x,hx⟩:=sur f₀
  refine ⟨div x.val,div_cut x.val,fun i↦congrArg (fun v:closed↦(v.val i).val) hx,?_⟩
  simpa only [hx] using price x

private theorem physical_original_primitive_cut
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj:Function.Injective S)
    (mode : ∀a,S (tensorHermiteMode a)=B a) (m:ℝ) (hm:0<m)
    (U:Matrix (Fin n) (Fin 2) ℂ) (gram:(twoColumnGram U).PosDef) :
    ∃ K:ℝ,0<K ∧ ∀«D»:ℕ,∀f:Fin 2→PrimitivePolynomial n,
      (∀i,f i∈restrictTotalDegree (Fin n) ℂ «D») →
      gaussianPolynomialDerivative m (U.col 0) (f 1)=gaussianPolynomialDerivative m (U.col 1) (f 0) →
      ∃u∈restrictTotalDegree (Fin n) ℂ («D»+1),
        (∀i,gaussianPolynomialDerivative m (U.col i) u=f i) ∧ ‖S u‖≤K*∑i,‖S (f i)‖ := by
  obtain ⟨K,_,hK,primitive⟩ := physical_original_primitive_cut_measured B S inj mode m hm U gram
  exact ⟨K,hK,primitive⟩


private abbrev PhysicalOccupationShell (n d:ℕ) := {a:Fin n→ℕ // ∑i,a i=d}

local instance physicalOccupationShellFintype (n d:ℕ) :
    Fintype (PhysicalOccupationShell n d) := by
  classical
  let f:=fun a:PhysicalOccupationShell n d↦fun i:Fin n↦(⟨a.val i,by
    have h: a.val i≤∑j,a.val j:=Finset.single_le_sum (fun j _↦Nat.zero_le (a.val j)) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (h.trans a.property.le)⟩:Fin (d+1))
  have inject:Function.Injective f:=by
    intro x y eqn;apply Subtype.ext;funext i
    exact congrArg Fin.val (congrFun eqn i)
  exact Fintype.ofInjective f inject

private theorem physical_shell_group {V:Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (v:(Fin n→ℕ)→V) (x:V) (h:HasSum v x) :
    HasSum (fun d:ℕ↦∑a:PhysicalOccupationShell n d,v a.val) x := by
  let size:=fun a:Fin n→ℕ↦∑i,a i
  have hσ:=((Equiv.sigmaFiberEquiv size).hasSum_iff).mpr h
  exact hσ.sigma (fun d↦hasSum_fintype (fun a:PhysicalOccupationShell n d↦v a.val))

private theorem physical_schwartz_original_expansion
    (B:HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (original:∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ))
    (f:SchwartzMap Model ℂ) (rapid:∀q:ℕ,Summable (fun a:Fin n→ℕ↦
      ‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^q)) :
    let Z:ℂ:=(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)
    HasSum (fun a:Fin n→ℕ↦(Z*B.repr (f.toLp 2 volume) a) • physicalCartesianMode a) f := by
  classical
  intro Z
  let c:=fun a:Fin n→ℕ↦Z*B.repr (f.toLp 2 volume) a
  obtain ⟨g,hs,_⟩:=physical_schwartz_hasSum (fun a↦c a • physicalCartesianMode a) (by
    intro k j
    obtain ⟨r,nonneg,paid⟩:=physical_cartesian_mode_seminorm_price (n:=n) k j
    apply ((rapid (n+k+j)).mul_left (‖Z‖*r)).of_nonneg_of_le (fun _↦apply_nonneg _ _)
    intro a
    rw [map_smul_eq_mul,show ‖c a‖=‖Z‖*‖B.repr (f.toLp 2 volume) a‖ from norm_mul _ _]
    calc
      _≤(‖Z‖*‖B.repr (f.toLp 2 volume) a‖)*(r*physicalOccupationHeight a^(n+k+j)):=
        mul_le_mul_of_nonneg_left (paid a) (by positivity)
      _=_:=by ring)
  let project:=SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have basis (a:Fin n→ℕ):project (Z • physicalCartesianMode a)=B a := by
    apply Lp.ext
    filter_upwards [(Z • physicalCartesianMode a).coeFn_toLp 2 volume,original a] with x hx h
    change (↑((Z • physicalCartesianMode a).toLp 2 volume) : Model → ℂ) x = (B a : Model → ℂ) x
    rw [hx,h];simp [Z,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
  have read (a:Fin n→ℕ):project (c a • physicalCartesianMode a)=B.repr (f.toLp 2 volume) a • B a := by
    rw [←basis a,←map_smul,smul_smul,show c a=B.repr (f.toLp 2 volume) a*Z from mul_comm _ _]
  have full:=hs.mapL project
  simp only [read] at full
  have eqn:g=f:=SchwartzMap.injective_toLp 2 volume (full.unique (B.hasSum_repr (f.toLp 2 volume)))
  rw [eqn] at hs
  exact hs

private theorem physical_derivative_mode_support
    (B:HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S:PrimitivePolynomial n→ₗ[ℂ]PrimitiveL2 n) (same:∀a,S (tensorHermiteMode a)=B a)
    (m:ℝ) (u:Fin n→ℂ) (a b:Fin n→ℕ) (outside:(∑i,a i)≠(∑i,b i)+1) :
    inner ℂ (B b) (S (gaussianPolynomialDerivative m u (tensorHermiteMode a)))=0 := by
  classical
  have site (i:Fin n):inner ℂ (B b) (S (pderiv i (tensorHermiteMode a)))=0 := by
    cases ai:a i with
    | zero =>
      have vacuum:=pderiv_tensorHermiteMode_vacuum i a
      rw [←ai,Function.update_eq_self] at vacuum
      rw [vacuum,map_zero,inner_zero_right]
    | succ t =>
      have lower:=pderiv_tensorHermiteMode_succ i a t
      rw [←ai,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at lower
      have missing:b≠Function.update a i t := by
        intro h
        have step (j:Fin n):a j=Function.update a i t j+(if j=i then 1 else 0) := by
          by_cases eqn:j=i
          · subst j;simp [ai]
          · simp [eqn]
        apply outside
        rw [h]
        calc
          (∑j,a j)=∑j,(Function.update a i t j+(if j=i then 1 else 0)):=
            Finset.sum_congr rfl fun j _↦step j
          _=_:=by rw [Finset.sum_add_distrib]; simp
      rw [lower,map_smul,same,inner_smul_right,orthonormal_iff_ite.mp B.orthonormal,
        if_neg missing,mul_zero]
  change inner ℂ (B b) (S ((Real.sqrt (2*m):ℂ) • ∑i,C (u i)*pderiv i (tensorHermiteMode a)))=0
  simp only [←MvPolynomial.smul_eq_C_mul,map_sum,map_smul,inner_smul_right,inner_sum,site,
    mul_zero,Finset.sum_const_zero]


set_option maxHeartbeats 5800000 in
/-- A compatible pair of physical Schwartz rows has a Cartesian Schwartz primitive.
Its unnormalized physical Hermite coefficients are grouped by total occupation before
taking the primitive, so differentiating a shell tests exactly its predecessor. -/
theorem physical_schwartz_closed_row_primitive_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj : Function.Injective S)
    (original : ∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ))
    (actual : ∀p,(S p:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ))
    (weighted : ∀f:SchwartzMap Model ℂ,∀v:ℕ,∃g:SchwartzMap Model ℂ,∀α:Fin n→ℕ,
      B.repr (g.toLp 2 volume) α=(((1+∑i,α i:ℕ):ℂ)^v)*B.repr (f.toLp 2 volume) α)
    (m:ℝ) (hm:0<m) (U:Matrix (Fin n) (Fin 2) ℂ)
    (gram:(twoColumnGram U).PosDef) (h:Fin 2→SchwartzMap Model ℂ)
    (compatible:physicalSchwartzRow m (U.col 0) false (h 1)=
      physicalSchwartzRow m (U.col 1) false (h 0)) :
    ∃ X:SchwartzMap Model ℂ, (∀i,physicalSchwartzRow m (U.col i) false X=h i) ∧
      (∃ piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧
        ∀k j:ℕ,Summable (fun d↦SchwartzMap.seminorm ℂ k j (piece d)) ∧
          SchwartzMap.seminorm ℂ k j X≤∑'d,SchwartzMap.seminorm ℂ k j (piece d)) ∧
      ∀ w j : ℕ, ∀ R : ℝ, 0≤R →
        (∀ N:ℕ, ∀ p:PrimitivePolynomial n,p∈restrictTotalDegree (Fin n) ℂ N →
           SchwartzMap.seminorm ℂ w j (physicalGaussianMode p)≤R*((N:ℝ)+1)^(n+(n+w+j))*‖S p‖) →
        SchwartzMap.seminorm ℂ w j X ≤
          (R*(2:ℝ)^(n+(n+w+j))*ordinaryPrimitiveGramPrice m U*
            ‖(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)‖) *
          ∑ i : Fin 2, ∑' α : Fin n→ℕ,
            ‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^(n+(n+w+j)) := by
  classical
  have same (a:Fin n→ℕ):S (tensorHermiteMode a)=B a :=
    Lp.ext ((actual (tensorHermiteMode a)).trans (original a).symm)
  obtain ⟨K,formula,positive,primitive⟩:=physical_original_primitive_cut_measured B S inj same m hm U gram
  let Z:ℂ:=(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)
  let op:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) false
  let dOp:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let coeff:=fun (i:Fin 2) (a:Fin n→ℕ)↦Z*B.repr ((h i).toLp 2 volume) a
  let hpoly:=fun (i:Fin 2) (k:ℕ)↦∑a:PhysicalOccupationShell n k,coeff i a.val • tensorHermiteMode a.val
  have rapid (i:Fin 2) (q:ℕ):Summable (fun a:Fin n→ℕ↦
      ‖B.repr ((h i).toLp 2 volume) a‖*physicalOccupationHeight a^q) :=
    physical_source_weighted_l1 B (h i) (weighted (h i)) q
  have expansion (i:Fin 2):HasSum (fun a:Fin n→ℕ↦coeff i a • physicalCartesianMode a) (h i) :=
    physical_schwartz_original_expansion B original (h i) (rapid i)
  have cut (k:ℕ) (i:Fin 2):hpoly i k∈restrictTotalDegree (Fin n) ℂ k := by
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    rw [←tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨a.val,a.property.le,rfl⟩
  let lift:=Z • SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have phys (p:PrimitivePolynomial n):lift (physicalGaussianMode p)=S p := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul Z ((physicalGaussianMode p).toLp 2 volume),
      (physicalGaussianMode p).coeFn_toLp 2 volume,actual p] with x hx he hs
    change (Z • (physicalGaussianMode p).toLp 2 volume : PrimitiveL2 n) x=S p x
    rw [hx,hs,Pi.smul_apply,smul_eq_mul,he,physicalGaussianMode_apply]
    dsimp only [Z,physicalPolynomialValue];ring
  have closed (k:ℕ):dOp 0 (hpoly 1 k)=dOp 1 (hpoly 0 k) := by
    apply inj
    apply B.repr.injective
    apply lp.ext
    funext b
    rw [B.repr_apply_apply,B.repr_apply_apply]
    let read:SchwartzMap Model ℂ→L[ℂ]ℂ:=(innerSL ℂ (B b)).comp lift
    let term:=fun (i j:Fin 2) (a:Fin n→ℕ)↦
      coeff j a*inner ℂ (B b) (S (dOp i (tensorHermiteMode a)))
    have tested (i j:Fin 2):HasSum (term i j) (read (op i (h j))) := by
      have applied:=((expansion j).mapL (op i)).mapL read
      exact applied.congr_fun (fun a↦by
        rw [map_smul,map_smul,(physicalSchwartzRow_mode m (U.col i) (tensorHermiteMode a)).1]
        change _=coeff j a * inner ℂ (B b) (lift (physicalGaussianMode _))
        rw [phys])
    let total:=fun d:ℕ↦∑a:PhysicalOccupationShell n d,(term 0 1 a.val-term 1 0 a.val)
    have all:HasSum total 0 := by
      refine physical_shell_group (n := n) (fun a : Fin n → ℕ ↦ term 0 1 a - term 1 0 a) (0 : ℂ) ?_
      have sub:=(tested 0 1).sub (tested 1 0)
      simpa only [show op 0 (h 1)=op 1 (h 0) from compatible,sub_self] using sub
    have other (s:ℕ) (hs:s≠(∑i,b i)+1):total s=0 := by
      apply Finset.sum_eq_zero
      intro a _
      have outside:(∑i,a.val i)≠(∑i,b i)+1:=fun eqn↦hs (a.property.symm.trans eqn)
      dsimp only [term]
      rw [physical_derivative_mode_support B S same m _ a.val b outside,
        physical_derivative_mode_support B S same m _ a.val b outside,mul_zero,mul_zero,sub_self]
    have allzero:total k=0 := by
      by_cases which:k=(∑i,b i)+1
      · subst k; exact (tsum_eq_single _ other).symm.trans all.tsum_eq
      · exact other k which
    dsimp only [total,term] at allzero
    rw [Finset.sum_sub_distrib,sub_eq_zero] at allzero
    simpa only [hpoly,map_sum,map_smul,inner_sum,inner_smul_right] using allzero
  choose u degree read bound using fun k↦primitive k (fun i↦hpoly i k) (cut k) (closed k)
  let piece:=fun k:ℕ↦physicalGaussianMode (u k)
  let mass:=fun (q:ℕ) (i:Fin 2) (k:ℕ)↦∑a:PhysicalOccupationShell n k,
    ‖B.repr ((h i).toLp 2 volume) a.val‖*physicalOccupationHeight a.val^q
  have massHas (q:ℕ) (i:Fin 2) : HasSum (mass q i)
      (∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) :=
    physical_shell_group _ _ (rapid i q).hasSum
  have totalHas (q:ℕ) : HasSum (fun k:ℕ↦∑i:Fin 2,mass q i k)
      (∑i:Fin 2,∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) := by
    simpa only [Fin.sum_univ_two] using (massHas q 0).add (massHas q 1)
  have major (w j:ℕ) (R:ℝ) (nonneg:0≤R)
      (semin:∀N:ℕ,∀p:PrimitivePolynomial n,p∈restrictTotalDegree (Fin n) ℂ N →
        SchwartzMap.seminorm ℂ w j (physicalGaussianMode p)≤R*((N:ℝ)+1)^(n+(n+w+j))*‖S p‖)
      (k:ℕ) : SchwartzMap.seminorm ℂ w j (piece k) ≤
        (R*(2:ℝ)^(n+(n+w+j))*K*‖Z‖)*∑ i : Fin 2, mass (n+(n+w+j)) i k := by
    let q:=n+(n+w+j)
    let R₀:=R*(2:ℝ)^q*K*‖Z‖
    let height:ℝ:=(k:ℝ)+1
    have hheight:0≤height:=by dsimp [height];positivity
    have count (i:Fin 2):‖S (hpoly i k)‖≤‖Z‖*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖ := by
      calc
        _=‖∑a:PhysicalOccupationShell n k,coeff i a.val • B a.val‖:=by simp only [hpoly,map_sum,map_smul,same]
        _≤∑a:PhysicalOccupationShell n k,‖coeff i a.val • B a.val‖:=norm_sum_le _ _
        _=_:=by simp only [norm_smul,B.orthonormal.norm_eq_one,mul_one,coeff,norm_mul,Finset.mul_sum]
    have heightTempered:(((k+1:ℕ):ℝ)+1)^q≤(2:ℝ)^q*height^q := by
      rw [←mul_pow];apply pow_le_pow_left₀ (by positivity)
      dsimp only [height];push_cast;nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
    have fold (i:Fin 2):mass q i k=height^q*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖ := by
      dsimp only [mass];rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have eq:physicalOccupationHeight a.val=height:=by dsimp [physicalOccupationHeight,height];rw [a.property];push_cast;ring
      rw [eq,mul_comm]
    have sums:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin 2) _↦count i)
    calc
      _≤R*(((k+1:ℕ):ℝ)+1)^q*‖S (u k)‖:=semin (k+1) (u k) (degree k)
      _≤(R*((2:ℝ)^q*height^q))*(K*∑i:Fin 2,(‖Z‖*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heightTempered nonneg)
          ((bound k).trans (mul_le_mul_of_nonneg_left sums positive.le)) (norm_nonneg _)
          (mul_nonneg nonneg (mul_nonneg (by positivity) (pow_nonneg hheight _)))
      _=R₀*∑i:Fin 2,mass q i k:=by simp only [fold,←Finset.mul_sum];dsimp [R₀];ring
  have paid (w j:ℕ):Summable (fun k↦SchwartzMap.seminorm ℂ w j (piece k)) := by
    obtain ⟨R,hR,semin⟩ := physical_cut_seminorm_price B S same w j
    exact ((totalHas _).summable.mul_left _).of_nonneg_of_le
      (fun _↦apply_nonneg _ _) (major w j R hR semin)
  obtain ⟨X,sum,prices⟩:=physical_schwartz_hasSum piece paid
  refine ⟨X,?_,⟨piece,sum,fun k j↦⟨paid k j,prices k j⟩⟩,?_⟩
  · intro i
    have term (k:ℕ):op i (piece k)=∑a:PhysicalOccupationShell n k,coeff i a.val • physicalCartesianMode a.val := by
      change physicalSchwartzRow m (U.col i) false (physicalGaussianMode (u k))=_
      rw [(physicalSchwartzRow_mode _ _ _).1,read k i]
      change physicalGaussianPolynomialMap (∑a:PhysicalOccupationShell n k,coeff i a.val • tensorHermiteMode a.val)=_
      simp only [map_sum,map_smul];rfl
    have sent:=sum.mapL (op i)
    simp only [term] at sent
    have group_i := physical_shell_group (n := n) (fun a : Fin n → ℕ ↦ coeff i a • physicalCartesianMode a) (h i) (expansion i)
    exact HasSum.unique sent group_i
  · intro w j R hR semin
    let q:=n+(n+w+j)
    let fee:=R*(2:ℝ)^q*K*‖Z‖
    have hs : HasSum (fun k:ℕ ↦ fee * ∑ i : Fin 2,mass q i k)
        (fee * ∑ i : Fin 2,∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) :=
      (totalHas q).mul_left fee
    rw [←formula]
    exact (prices w j).trans (((paid w j).tsum_le_tsum (major w j R hR semin) hs.summable).trans_eq hs.tsum_eq)

theorem physical_schwartz_closed_row_primitive (m:ℝ) (hm:0<m) (U:Matrix (Fin n) (Fin 2) ℂ)
    (gram:(twoColumnGram U).PosDef) (h:Fin 2→SchwartzMap Model ℂ)
    (compatible:physicalSchwartzRow m (U.col 0) false (h 1)=
      physicalSchwartzRow m (U.col 1) false (h 0)) :
    ∃ X:SchwartzMap Model ℂ, (∀i,physicalSchwartzRow m (U.col i) false X=h i) ∧
      ∃ piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧
        ∀k j:ℕ,Summable (fun d↦SchwartzMap.seminorm ℂ k j (piece d)) ∧
          SchwartzMap.seminorm ℂ k j X≤∑'d,SchwartzMap.seminorm ℂ k j (piece d) := by
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,inj,actual,_⟩ := physical_hermite_number_symmetric (n:=n)
  obtain ⟨X,eqn,series,_⟩ := physical_schwartz_closed_row_primitive_measured B S inj original actual
    (fun f v ↦ by obtain ⟨g,hg,_⟩ := weighted f v; exact ⟨g,hg⟩) m hm U gram h compatible
  exact ⟨X,eqn,series⟩

end PhysicalHermitePrimitive

#print axioms physical_schwartz_closed_row_primitive

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
