import CriticalEmbedding.Coefficients.PhysicalHermitePointPrices
import CriticalEmbedding.Coefficients.PhysicalHermiteDecay
import CriticalEmbedding.Coefficients.PhysicalHermiteCurl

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

section PhysicalHermiteSeminorm

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1 LineDeriv
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped LineDeriv

abbrev physicalCartesianMode (α:Fin n→ℕ) :=
  physicalGaussianMode (tensorHermiteMode α)

def physicalOccupationHeight (α:Fin n→ℕ) : ℝ := ((1+∑i,α i:ℕ):ℝ)

private theorem physicalOccupationHeight_update (α:Fin n→ℕ) (i:Fin n) (k:ℕ) (hk:k≤α i+1) :
    physicalOccupationHeight (Function.update α i k)≤2*physicalOccupationHeight α := by
  classical
  have split : (∑j,Function.update α i k j)=(∑j∈Finset.univ.erase i,α j)+k := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have base := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  dsimp only [physicalOccupationHeight]
  rw [split]
  exact_mod_cast (show 1+((∑j∈Finset.univ.erase i,α j)+k)≤2*(1+∑j,α j) by omega)

theorem physicalOccupationHeight_one (α:Fin n→ℕ) : 1≤physicalOccupationHeight α := by
  unfold physicalOccupationHeight
  exact_mod_cast Nat.le_add_right 1 _

private theorem physicalHermiteStep_le_height (α:Fin n→ℕ) (i:Fin n) {k:ℕ} (hk:k≤α i) :
    ‖hermiteStepCoeff k‖≤physicalOccupationHeight α := by
  have between : k≤∑l,α l := hk.trans (Finset.single_le_sum (f:=α) (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have term:‖hermiteStepCoeff k‖≤(k:ℝ)+1 := by
    change ‖((Real.sqrt ((k:ℝ)+1):ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    by_contra! h
    have big:1<Real.sqrt ((k:ℝ)+1):=lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg k)) h
    nlinarith only [Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1),h,
      mul_pos (sub_pos.mpr big) (Real.sqrt_pos.mpr (by positivity : 0<(k:ℝ)+1))]
  exact term.trans (by dsimp [physicalOccupationHeight];push_cast;exact_mod_cast (show k+1≤1+∑l,α l by omega))

private theorem physicalCartesianMode_sup (α:Fin n→ℕ) (x:Model) :
    ‖physicalCartesianMode α x‖≤ (2*(1+Real.sqrt (2*Real.pi)))^n * (physicalOccupationHeight α)^n := by
  classical
  have shape : physicalCartesianMode α x=∏i,physicalHermiteFactor (α i) (x i) := by
    simp only [physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,
      physical_hermite_eval_product,physicalHermiteFactor,Finset.prod_mul_distrib]
    congr 1
    rw [←Complex.ofReal_prod,←Real.exp_sum]
    congr 2
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [←Finset.sum_div,Finset.sum_neg_distrib]
  rw [shape,norm_prod]
  calc
    _≤∏i:Fin n,(2*(1+Real.sqrt (2*Real.pi))*physicalOccupationHeight α) := by
      apply Finset.prod_le_prod₀ (fun _ _↦norm_nonneg _)
      intro i _
      apply (physical_hermite_coordinate_point_price (α i) (x i)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [physicalOccupationHeight];push_cast
      have hi : α i≤∑l,α l := Finset.single_le_sum (f:=α) (fun l _↦Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast (show α i+1≤1+∑l,α l by omega)
    _=_ := by simp [mul_pow]

private theorem physicalMode_smul (z:ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalGaussianMode (z • p)=z • physicalGaussianMode p := by
  ext x
  simp [physicalGaussianMode_apply,physicalPolynomialValue,MvPolynomial.smul_eq_C_mul,mul_assoc]

private theorem physicalCartesianMode_shift (α:Fin n→ℕ) (i:Fin n) :
    ∃(lo hi:Fin n→ℕ) (s t:ℂ), ‖s‖≤physicalOccupationHeight α ∧ ‖t‖≤physicalOccupationHeight α ∧
      physicalOccupationHeight lo≤2*physicalOccupationHeight α ∧
      physicalOccupationHeight hi≤2*physicalOccupationHeight α ∧
      (2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α)=
        s • physicalCartesianMode lo+t • physicalCartesianMode hi ∧
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode α)=
        (1/2:ℂ) • (s • physicalCartesianMode lo-t • physicalCartesianMode hi) := by
  classical
  let p:=tensorHermiteMode α
  let hi:=Function.update α i (α i+1)
  let t:=hermiteStepCoeff (α i)
  have up:polynomialCreation i p=t • tensorHermiteMode hi := by
    simpa only [p,hi,t,Function.update_eq_self,MvPolynomial.smul_eq_C_mul] using
      polynomialCreation_tensorHermiteMode i α (α i)
  obtain ⟨lo,s,sc,loc,down⟩ : ∃(lo:Fin n→ℕ)(s:ℂ),‖s‖≤physicalOccupationHeight α ∧
      physicalOccupationHeight lo≤2*physicalOccupationHeight α ∧ pderiv i p=s • tensorHermiteMode lo := by
    cases h:α i with
    | zero =>
      refine ⟨α,0,by simpa using (zero_le_one.trans (physicalOccupationHeight_one α)),
        by linarith [physicalOccupationHeight_one α],?_⟩
      have eq:=pderiv_tensorHermiteMode_vacuum i α
      rw [←h,Function.update_eq_self] at eq
      simpa only [p,zero_smul] using eq
    | succ k =>
      refine ⟨Function.update α i k,hermiteStepCoeff k,physicalHermiteStep_le_height α i (by omega),
        physicalOccupationHeight_update α i k (by omega),?_⟩
      have eq:=pderiv_tensorHermiteMode_succ i α k
      rw [←h,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at eq
      exact eq
  have twice: (2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α)=
      s • physicalCartesianMode lo+t • physicalCartesianMode hi := by
    have mode (q:MvPolynomial (Fin n) ℂ) :
        physicalGaussianMode (polynomialCreation i q)+physicalGaussianMode (pderiv i q)=
        (2:ℂ) • physicalGaussianHalfCoordinate i (physicalGaussianMode q) := by
      ext x
      simp only [SchwartzMap.add_apply,SchwartzMap.smul_apply,smul_eq_mul,physicalGaussianHalfCoordinate_apply,
        physicalGaussianMode_apply,physicalPolynomialValue,polynomialCreation,map_sub,map_mul,eval_X]
      ring
    simpa only [up,down,physicalMode_smul,add_comm] using (mode p).symm
  refine ⟨lo,hi,s,t,sc,physicalHermiteStep_le_height α i le_rfl,loc,
    physicalOccupationHeight_update α i _ le_rfl,twice,?_⟩
  have eq:=physicalGaussianMode_partial p i
  rw [down,physicalMode_smul] at eq
  rw [show ∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode α)=_ from eq]
  ext x
  have val:=congrArg (fun g:SchwartzMap Model ℂ↦g x) twice
  simp only [SchwartzMap.smul_apply,SchwartzMap.add_apply,SchwartzMap.sub_apply,smul_eq_mul] at val ⊢
  linear_combination -(1/2:ℂ)*val

private theorem physicalCartesian_ladder_price (T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ) (q:ℕ) (R:ℝ)
    (hr:0≤R) (bound:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q) (a:Fin n→ℕ) :
    let limit:=(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1)
    (∀i:Fin n,‖T ((2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode a))‖≤limit) ∧
    (∀i:Fin n,‖T (∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode a))‖≤limit) := by
  intro limit
  have step (s:ℂ) (b:Fin n→ℕ) (hs:‖s‖≤physicalOccupationHeight a)
      (hb:physicalOccupationHeight b≤2*physicalOccupationHeight a) :
      ‖T (s • physicalCartesianMode b)‖≤(2:ℝ)^q*R*physicalOccupationHeight a^(q+1) := calc
    _ = ‖s‖*‖T (physicalCartesianMode b)‖ := by rw [map_smul,norm_smul]
    _ ≤ physicalOccupationHeight a*(R*(2*physicalOccupationHeight a)^q) :=
      mul_le_mul hs ((bound b).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (physicalOccupationHeight_one b)) hb q) hr)) (norm_nonneg _)
          (zero_le_one.trans (physicalOccupationHeight_one a))
    _ = _ := by rw [mul_pow,pow_succ];ring
  have both (i:Fin n) := physicalCartesianMode_shift a i
  constructor <;> intro i
  · obtain ⟨lo,hi,s,t,hs,ht,hl,hh,raised,_⟩:=both i
    rw [raised,map_add]
    apply (norm_add_le _ _).trans
    dsimp only [limit]; rw [pow_succ (2:ℝ)]
    linarith only [step s lo hs hl,step t hi ht hh]
  · obtain ⟨lo,hi,s,t,hs,ht,hl,hh,_,diff⟩:=both i
    rw [diff,map_smul,norm_smul,map_sub]
    have normHalf : ‖(1/2:ℂ)‖≤1 := by norm_num [norm_div]
    refine (mul_le_of_le_one_left (norm_nonneg _) normHalf).trans ((norm_sub_le _ _).trans ?_)
    dsimp only [limit]; rw [pow_succ (2:ℝ)]
    linarith only [step s lo hs hl,step t hi ht hh]

private def physicalTestValue (k:ℕ) (x:Model) : SchwartzMap Model ℂ →ₗ[ℂ] ℂ where
  toFun f:=((‖x‖^k:ℝ):ℂ)*f x
  map_add' f g:=mul_add _ _ _
  map_smul' c f:=by change _*(c*f x)=c*(_*f x);ring

private theorem physicalModel_sum_axis (v:Model) : ∑i:Fin n,v i • EuclideanSpace.single i (1:ℝ)=v := by
  classical
  ext j
  simp [PiLp.single_apply,PiLp.smul_apply, Pi.single_apply]

private theorem physicalModel_norm_sum (x:Model) : ‖x‖≤∑i,‖x i‖ := by
  calc
    _=‖∑i,x i • EuclideanSpace.single i (1:ℝ)‖:=by rw [physicalModel_sum_axis]
    _≤∑i,‖x i • EuclideanSpace.single i (1:ℝ)‖:=norm_sum_le _ _
    _=_:=by simp [norm_smul,EuclideanSpace.single,PiLp.norm_single]

private theorem physicalCartesian_weighted_values (k:ℕ) :
    ∃ R:ℝ,0≤R ∧ ∀x:Model,∀α:Fin n→ℕ,‖physicalTestValue k x (physicalCartesianMode α)‖≤
      R*physicalOccupationHeight α^(n+k) := by
  induction k with
  | zero =>
    refine ⟨(2*(1+Real.sqrt (2*Real.pi)))^n,by positivity,?_⟩
    intro x α
    simpa [physicalTestValue] using physicalCartesianMode_sup α x
  | succ k ih =>
    obtain ⟨R,hr,prices⟩:=ih
    let q:=n+k
    refine ⟨(n:ℝ)*(2:ℝ)^(q+1)*R,by positivity,?_⟩
    intro x α
    have axes:=(physicalCartesian_ladder_price (physicalTestValue k x) q R hr (prices x) α).1
    let val:=‖physicalTestValue k x (physicalCartesianMode α)‖
    have repr (i:Fin n):‖x i‖*val=‖physicalTestValue k x ((2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α))‖ := by
      change _=‖(↑(‖x‖^k):ℂ)*(2*physicalGaussianHalfCoordinate i (physicalCartesianMode α) x)‖
      rw [physicalGaussianHalfCoordinate_apply,show (2:ℂ)*((↑(x i)/2)*physicalCartesianMode α x)=
        (x i:ℂ)*physicalCartesianMode α x by ring,mul_left_comm,norm_mul,Complex.norm_real]
      rfl
    calc
      _=‖x‖*val := by simp [val,physicalTestValue,pow_succ,mul_assoc,mul_left_comm,mul_comm,norm_mul]
      _≤(∑i,‖x i‖)*val:=mul_le_mul_of_nonneg_right (physicalModel_norm_sum x) (norm_nonneg _)
      _=∑i,‖x i‖*val:=Finset.sum_mul _ _ _
      _≤∑i:Fin n,(2:ℝ)^(q+1)*R*physicalOccupationHeight α^(q+1):=
        Finset.sum_le_sum fun i _↦(repr i).le.trans (axes i)
      _=_:=by simp [q,Nat.add_assoc,mul_assoc]

private theorem physicalCartesian_directional_price (T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ) (q:ℕ) (R:ℝ) (hr:0≤R)
    (bound:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q)
    (v:Model) (hv:‖v‖≤1) (a:Fin n→ℕ) :
    ‖T (∂_{v} (physicalCartesianMode a))‖≤(n:ℝ)*(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1) := by
  classical
  have decomp (f:SchwartzMap Model ℂ):∂_{v} f=∑i:Fin n,(v i:ℂ) • (∂_{EuclideanSpace.single i (1:ℝ)} f) := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
    nth_rw 1 [←physicalModel_sum_axis v]
    simp only [map_sum,map_smul,Complex.real_smul,smul_eq_mul]
  have axes:=(physicalCartesian_ladder_price T q R hr bound a).2
  rw [decomp,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑i:Fin n,(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v i).trans hv)).trans (axes i)
    _=_ := by simp [mul_assoc]

/-- Every physical-space Schwartz seminorm of a Cartesian Gaussian mode is
polynomially bounded in its total occupation. -/
theorem physical_cartesian_mode_seminorm_price (k l:ℕ) :
    ∃R:ℝ,0≤R ∧ ∀a:Fin n→ℕ,SchwartzMap.seminorm ℂ k l (physicalCartesianMode a)≤
      R*physicalOccupationHeight a^(n+k+l) := by
  classical
  have words (j:ℕ) : ∃R:ℝ,0≤R ∧ ∀x:Model,∀v:Fin j→Model,(∀i,‖v i‖≤1)→∀a:Fin n→ℕ,
      ‖physicalTestValue k x (∂^{v} (physicalCartesianMode a))‖≤R*physicalOccupationHeight a^(n+k+j) := by
    induction j with
    | zero =>
      obtain ⟨R,hr,bound⟩:=physicalCartesian_weighted_values (n:=n) k
      exact ⟨R,hr,fun x v _ a↦by simpa using bound x a⟩
    | succ j ih =>
      obtain ⟨R,hr,bound⟩:=ih
      let q:=n+k+j
      refine ⟨(n:ℝ)*(2:ℝ)^(q+1)*R,by positivity,?_⟩
      intro x v unit a
      let T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ:=(physicalTestValue k x).comp
        (iteratedLineDerivOpCLM ℂ (SchwartzMap Model ℂ) (Fin.init v)).toLinearMap
      have prev:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q :=
        bound x (Fin.init v) (fun i↦unit i.castSucc)
      rw [iteratedLineDerivOp_succ_right]
      exact physicalCartesian_directional_price T q R hr prev _ (unit (Fin.last j)) a
  obtain ⟨R,hr,cost⟩:=words l
  refine ⟨R,hr,?_⟩
  intro a
  let C:=R*physicalOccupationHeight a^(n+k+l)
  have positive:0≤C:=mul_nonneg hr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  apply SchwartzMap.seminorm_le_bound ℂ k l _ positive
  intro x
  let «D»:=iteratedFDeriv ℝ l (physicalCartesianMode a) x
  let W:= (‖x‖^k:ℝ) • «D»
  have bound (v:Fin l→Model) (unit:∀j,‖v j‖≤1) : ‖W v‖≤C := by
    have eq:=cost x v unit a
    simpa [physicalTestValue,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,W,«D»,
      norm_smul,norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using eq
  have op:‖W‖≤C := by
    apply ContinuousMultilinearMap.opNorm_le_bound positive
    intro t
    let v:=fun i:Fin l↦(‖t i‖:ℝ)⁻¹ • t i
    have unit (i:Fin l):‖v i‖≤1 := by
      by_cases h:t i=0
      · simp [v,h]
      · simp [v,norm_smul,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have undo (i:Fin l):‖t i‖ • v i=t i := by
      by_cases h:t i=0
      · simp [v,h]
      · simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
    calc
      ‖W t‖=‖W (fun i↦‖t i‖ • v i)‖:=by simp only [undo]
      _=(∏i,‖t i‖)*‖W v‖:=by rw [W.map_smul_univ,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun _ _↦norm_nonneg _)]
      _≤C*∏i,‖t i‖:=by rw [mul_comm C];exact mul_le_mul_of_nonneg_left (bound _ unit) (Finset.prod_nonneg fun _ _↦norm_nonneg _)
  simpa only [W,«D»,norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using op

private theorem physical_schwartz_series {I:Type*} (v:I→SchwartzMap Model ℂ)
    (paid:∀k j:ℕ,Summable (fun i↦SchwartzMap.seminorm ℂ k j (v i))) :
    ∃g:SchwartzMap Model ℂ,(∀x:Model,HasSum (fun i↦v i x) (g x)) ∧
      (∀j:ℕ,∀x:Model,HasSum (fun i↦iteratedFDeriv ℝ j (v i) x) (iteratedFDeriv ℝ j g x)) ∧
      ∀k j,SchwartzMap.seminorm ℂ k j g≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
  classical
  let value:Model→ℂ:=fun x↦∑'i,v i x
  let price:=fun (j:ℕ) (i:I)↦SchwartzMap.seminorm ℂ 0 j (v i)
  have smooth (i:I):ContDiff ℝ ∞ (v i):=(v i).smooth ⊤
  have bounded (j:ℕ) (i:I) (x:Model) : ‖iteratedFDeriv ℝ j (v i) x‖≤price j i :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (v i) j x
  have smoothValue:ContDiff ℝ ∞ value := contDiff_tsum (v:=price) smooth
    (fun j _↦paid 0 j) (fun j i x _↦bounded j i x)
  have jets (j:ℕ) (x:Model) : HasSum (fun i↦iteratedFDeriv ℝ j (v i) x) (iteratedFDeriv ℝ j value x) := by
    rw [show iteratedFDeriv ℝ j value x=_ from iteratedFDeriv_tsum_apply (v:=price) smooth
      (fun j _↦paid 0 j) (fun j i x _↦bounded j i x) (by simp) x]
    exact ((paid 0 j).of_norm_bounded (bounded j · x)).hasSum
  have decay (k j:ℕ) (x:Model) : ‖x‖^k*‖iteratedFDeriv ℝ j value x‖≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
    have weight:=pow_nonneg (norm_nonneg x) k
    have terms (i:I) : ‖((‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x)‖≤SchwartzMap.seminorm ℂ k j (v i) :=
      by rw [norm_smul,Real.norm_of_nonneg weight];exact SchwartzMap.le_seminorm ℂ k j (v i) x
    have sum:=(jets j x).const_smul (‖x‖^k)
    calc
      _=‖(‖x‖^k:ℝ) • iteratedFDeriv ℝ j value x‖:=by rw [norm_smul,Real.norm_of_nonneg weight]
      _=‖∑'i,(‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x‖:=by rw [sum.tsum_eq]
      _≤∑'i,‖(‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x‖:=
        norm_tsum_le_tsum_norm ((paid k j).of_nonneg_of_le (fun _↦norm_nonneg _) terms)
      _≤_:=((paid k j).of_nonneg_of_le (fun _↦norm_nonneg _) terms).tsum_le_tsum terms (paid k j)
  let g:SchwartzMap Model ℂ:=⟨value,smoothValue,fun k j↦⟨_,decay k j⟩⟩
  exact ⟨g,fun x↦((paid 0 0).of_norm_bounded (fun i↦SchwartzMap.norm_le_seminorm ℂ (v i) x)).hasSum,
    jets,fun k j↦SchwartzMap.seminorm_le_bound ℂ k j g (tsum_nonneg fun _↦apply_nonneg _ _) (decay k j)⟩

theorem occupation_summable_inverse_height :
    Summable (fun a:Fin n→ℕ↦(physicalOccupationHeight a^(2*n))⁻¹) := by
  classical
  let s:=fun i:ℕ↦(((i:ℝ)+1)^2)⁻¹
  have snon (i:ℕ):0≤s i:=by dsimp [s];positivity
  have paid:Summable s := by
    have raw:=(Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    apply raw.congr
    intro i
    simp [s,abs_of_nonneg (show 0≤(i:ℝ)+1 by positivity),Real.rpow_two,one_div]
  have product : Summable (fun a:Fin n→ℕ↦∏i,s (a i)) := by
    apply summable_of_sum_le (c:=(∑'i,s i)^n) (fun a↦Finset.prod_nonneg fun _ _↦snon _)
    intro K
    let box:=fun i:Fin n↦K.image (fun a↦a i)
    calc
      _≤∑a∈Fintype.piFinset box,∏i,s (a i) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha↦Fintype.mem_piFinset.mpr fun i↦Finset.mem_image_of_mem _ ha) (fun _ _ _↦Finset.prod_nonneg fun _ _↦snon _)
      _=∏i,∑k∈box i,s k:=(Finset.prod_univ_sum box fun _↦s).symm
      _≤∏_:Fin n,∑'k,s k:=Finset.prod_le_prod₀ (fun _ _↦Finset.sum_nonneg fun _ _↦snon _)
        (fun i _↦paid.sum_le_tsum (box i) fun k _↦snon k)
      _=_:=by simp
  apply product.of_nonneg_of_le (fun a↦inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _))
  intro a
  have hp:0<physicalOccupationHeight a:=zero_lt_one.trans_le (physicalOccupationHeight_one a)
  have bound (i:Fin n): (physicalOccupationHeight a^2)⁻¹≤s (a i) := by
    have le : (a i:ℝ)+1≤physicalOccupationHeight a := by
      have entry:=Finset.single_le_sum (s:=Finset.univ) (f:=a) (fun i _↦Nat.zero_le _) (Finset.mem_univ i)
      dsimp [physicalOccupationHeight];exact_mod_cast (show a i+1≤1+∑j,a j by omega)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) le 2)
  simpa [←pow_mul,←inv_pow] using
    (Finset.prod_le_prod₀ (s:=Finset.univ) (show ∀i:Fin n,i∈Finset.univ→0≤(physicalOccupationHeight a^2)⁻¹ from fun _ _↦by positivity)
      (fun i _↦bound i))

def physicalGaussianPolynomialMap : MvPolynomial (Fin n) ℂ→ₗ[ℂ]SchwartzMap Model ℂ where
  toFun:=physicalGaussianMode
  map_add' p q:=by ext x;simp [physicalGaussianMode_apply,physicalPolynomialValue,add_mul]
  map_smul':=physicalMode_smul

theorem physical_cut_seminorm_price
    (B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)))
    (S:MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume:Measure Model))
    (same:∀a,S (tensorHermiteMode a)=B a) (k j:ℕ) :
    ∃R:ℝ,0≤R ∧ ∀«D»:ℕ,∀p:MvPolynomial (Fin n) ℂ,p∈restrictTotalDegree (Fin n) ℂ «D»→
      SchwartzMap.seminorm ℂ k j (physicalGaussianMode p)≤R*((«D»:ℝ)+1)^(n+(n+k+j))*‖S p‖ := by
  classical
  obtain ⟨R,hr,mode⟩:=physical_cartesian_mode_seminorm_price (n:=n) k j
  refine ⟨R,hr,?_⟩
  intro «D»
  let box:=Fintype.piFinset (fun _:Fin n↦Finset.range («D»+1))
  let cut:=box.filter (fun a↦∑i,a i≤«D»)
  let q:=n+k+j
  have mem (a:Fin n→ℕ):a∈cut ↔ ∑i,a i≤«D» := by
    constructor
    · exact fun ha↦(Finset.mem_filter.mp ha).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i↦Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.single_le_sum (f:=a) (fun l _↦Nat.zero_le _) (Finset.mem_univ i)).trans h))),h⟩
  have boxCard:box.card=(«D»+1)^n := by
    simpa [box] using (Finset.prod_univ_sum (fun _:Fin n↦Finset.range («D»+1)) (fun (_:Fin n) (_:ℕ)↦(1:ℕ))).symm
  have card:cut.card≤(«D»+1)^n := (Finset.card_le_card (Finset.filter_subset _ _)).trans boxCard.le
  intro p hp
  have expan:p=∑a∈cut,(B.repr (S p) a) • tensorHermiteMode a := by
    rw [←tensorHermiteMode_span_totalDegree] at hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨a,ha,rfl⟩:=h
      have dot (b:Fin n→ℕ):B.repr (S (tensorHermiteMode a)) b=if b=a then 1 else 0 := by
        rw [same,B.repr_apply_apply,orthonormal_iff_ite.mp B.orthonormal]
      simp [dot,(mem a).mpr ha]
    | zero => simp
    | add p q _ _ ep eq =>
      conv_lhs => rw [ep,eq]
      simp only [map_add,lp.coeFn_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    | smul c p _ ep =>
      conv_lhs => rw [ep]
      simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_smul,Finset.smul_sum]
      rfl
  let semin : Seminorm ℂ (SchwartzMap Model ℂ) := SchwartzMap.seminorm ℂ k j
  calc
    semin (physicalGaussianMode p)=semin (∑a∈cut,(B.repr (S p) a) • physicalCartesianMode a) := by
      apply congrArg semin
      change physicalGaussianPolynomialMap p=_
      conv_lhs => rw [expan]
      simp only [map_sum,map_smul];rfl
    _≤∑a∈cut,semin ((B.repr (S p) a) • physicalCartesianMode a):=Finset.map_sum_le_sum semin _ _
    _≤∑_a∈cut,‖S p‖*(R*((«D»:ℝ)+1)^q) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [map_smul_eq_mul]
      have price:=mode a
      have h:physicalOccupationHeight a≤(«D»:ℝ)+1 := by
        dsimp [physicalOccupationHeight];exact_mod_cast (show 1+∑i,a i≤«D»+1 by have:= (mem a).mp ha;omega)
      exact mul_le_mul (by simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (B.repr (S p)) a)
        (price.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (physicalOccupationHeight_one a)) h q) hr))
        (apply_nonneg _ _) (norm_nonneg _)
    _≤((«D»:ℝ)+1)^n*(‖S p‖*(R*((«D»:ℝ)+1)^q)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _=R*((«D»:ℝ)+1)^(n+q)*‖S p‖ := by rw [pow_add];ring

theorem physical_source_weighted_l1
    (B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model))) (f:SchwartzMap Model ℂ)
    (rapid:∀J:ℕ,∃g:SchwartzMap Model ℂ,∀a:Fin n→ℕ,
      B.repr (g.toLp 2 volume) a=(((1+∑i,a i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) a) (Q:ℕ) :
    Summable (fun a:Fin n→ℕ↦‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^Q) := by
  obtain ⟨g,read⟩:=rapid (Q+2*n)
  apply ((occupation_summable_inverse_height (n:=n)).mul_left ‖g.toLp 2 volume‖).of_nonneg_of_le
    (fun a↦mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _))
  intro a
  have h:0<physicalOccupationHeight a:=zero_lt_one.trans_le (physicalOccupationHeight_one a)
  have coeff:‖B.repr (g.toLp 2 volume) a‖≤‖g.toLp 2 volume‖ := by
    simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (B.repr (g.toLp 2 volume)) a
  have same:‖B.repr (g.toLp 2 volume) a‖=physicalOccupationHeight a^(Q+2*n)*‖B.repr (f.toLp 2 volume) a‖ := by
    rw [read,norm_mul,norm_pow,Complex.norm_natCast];rfl
  rw [same,pow_add] at coeff
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos h _)]
  linarith only [coeff]

theorem physical_schwartz_hasSum {I:Type*} (v:I→SchwartzMap Model ℂ)
    (paid:∀k j:ℕ,Summable (fun i↦SchwartzMap.seminorm ℂ k j (v i))) :
    ∃g:SchwartzMap Model ℂ,HasSum v g ∧
      ∀k j,SchwartzMap.seminorm ℂ k j g≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
  classical
  obtain ⟨g,pt,_,price⟩:=physical_schwartz_series v paid
  refine ⟨g,?_,price⟩
  apply ((schwartz_withSeminorms ℂ Model ℂ).tendsto_nhds _ g).mpr
  rintro ⟨k,j⟩ eps he
  let P : Seminorm ℂ (SchwartzMap Model ℂ) := SchwartzMap.seminorm ℂ k j
  have tail:=tendsto_tsum_compl_atTop_zero (fun i↦P (v i))
  filter_upwards [tail.eventually_lt_const he] with s small
  let rem:=fun i:{i // i∉s}↦v i.val
  obtain ⟨rest,point,_,cost⟩:=physical_schwartz_series rem (fun k j↦(paid k j).subtype _)
  have eq:rest=g-∑i∈s,v i := by
    ext x
    exact (point x).unique (by simpa using (s.hasSum_iff_compl (f:=fun i↦v i x)).mp (pt x))
  change P ((∑i∈s,v i)-g)<eps
  rw [show (∑i∈s,v i)-g=-(g-∑i∈s,v i) from (neg_sub _ _).symm,map_neg_eq_map,←eq]
  exact (cost k j).trans_lt small

/-- The two actual rows, acting on Schwartz amplitudes relative to the square root
of the standard Gaussian density. The second row operator uses the conjugated
coefficient of the original adjoint row. -/
def physicalSchwartzRow (m:ℝ) (a:Fin n→ℂ) (adj:Bool) :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  (Real.sqrt (2*m):ℂ) • ∑ i:Fin n,
    let X:=SchwartzMap.smulLeftCLM ℂ (fun x:Model↦(x i:ℂ)/2)
    let «D»:=lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1:ℝ))
    if adj then (starRingEnd ℂ (a i)) • (X-«D») else a i • (X+«D»)

def physicalSchwartzRowCurl (m:ℝ) (U:Matrix (Fin n) (Fin 2) ℂ) :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  (physicalSchwartzRow m (U.col 1) false).comp (physicalSchwartzRow m (U.col 0) true)-
    (physicalSchwartzRow m (U.col 0) false).comp (physicalSchwartzRow m (U.col 1) true)

theorem physicalSchwartzRow_mode (m:ℝ) (a:Fin n→ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalSchwartzRow m a false (physicalGaussianMode p)=physicalGaussianMode (gaussianPolynomialDerivative m a p) ∧
    physicalSchwartzRow m a true (physicalGaussianMode p)=physicalGaussianMode (gaussianPolynomialAdjoint m a p) := by
  have down (i:Fin n):physicalGaussianHalfCoordinate i (physicalGaussianMode p)+
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=physicalGaussianMode (pderiv i p) := by
    rw [physicalGaussianMode_partial];abel
  have up (i:Fin n):physicalGaussianHalfCoordinate i (physicalGaussianMode p)-
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=physicalGaussianMode (polynomialCreation i p) := by
    rw [physicalGaussianMode_partial]
    ext x
    simp only [SchwartzMap.sub_apply,physicalGaussianHalfCoordinate_apply,physicalGaussianMode_apply,
      physicalPolynomialValue,polynomialCreation,map_sub,map_mul,eval_X]
    ring
  constructor
  · change _=physicalGaussianPolynomialMap ((Real.sqrt (2*m):ℂ) • ∑i,MvPolynomial.C (a i)*pderiv i p)
    simp only [physicalSchwartzRow,ite_false,Bool.false_eq_true,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_smul,map_sum,←MvPolynomial.smul_eq_C_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((a i) • ·) (down i)
  · change _=physicalGaussianPolynomialMap ((Real.sqrt (2*m):ℂ) • ∑i,MvPolynomial.C (starRingEnd ℂ (a i))*polynomialCreation i p)
    simp only [physicalSchwartzRow,ite_true,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,map_smul,map_sum,←MvPolynomial.smul_eq_C_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((starRingEnd ℂ (a i)) • ·) (up i)

theorem physicalSchwartzRowCurl_mode (m:ℝ) (U:Matrix (Fin n) (Fin 2) ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalSchwartzRowCurl m U (physicalGaussianMode p)=physicalGaussianMode (physicalRowCurl m U p) := by
  change _=physicalGaussianPolynomialMap (gaussianPolynomialDerivative m (U.col 1) (gaussianPolynomialAdjoint m (U.col 0) p)-
    gaussianPolynomialDerivative m (U.col 0) (gaussianPolynomialAdjoint m (U.col 1) p))
  rw [map_sub]
  simp only [physicalSchwartzRowCurl,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    (physicalSchwartzRow_mode _ _ _).2,(physicalSchwartzRow_mode _ _ _).1]
  rfl

end PhysicalHermiteSeminorm

#print axioms physical_cartesian_mode_seminorm_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
