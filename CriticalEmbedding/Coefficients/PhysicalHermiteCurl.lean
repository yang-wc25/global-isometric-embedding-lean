import CriticalEmbedding.Coefficients.PhysicalHermiteGram
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport
import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks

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

section PhysicalHermiteCurl

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate ComplexOrder

private theorem tensorHermiteMode_span_all (p : MvPolynomial (Fin n) ℂ) :
    p ∈ Submodule.span ℂ (Set.range (tensorHermiteMode («ι» := Fin n))) := by
  have inclusion : Submodule.span ℂ (tensorHermiteMode («ι»:=Fin n) '' {a | ∑i,a i≤p.totalDegree}) ≤
      Submodule.span ℂ (Set.range (tensorHermiteMode («ι»:=Fin n))) :=
    Submodule.span_mono (by rintro _ ⟨a,_,rfl⟩; exact ⟨a,rfl⟩)
  rw [tensorHermiteMode_span_totalDegree] at inclusion
  exact inclusion ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)

theorem physical_hermite_creation_adjoint
    (B : HilbertBasis (Fin n → ℕ) ℂ (Lp ℂ 2 (volume : Measure Model)))
    (S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model))
    (mode : ∀a, S (tensorHermiteMode a) = B a) (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    inner ℂ (S (cartesianCreator i p)) (S q) = inner ℂ (S p) (S (pderiv i q)) := by
  classical
  have gram := orthonormal_iff_ite.mp B.orthonormal
  have basisPair (a b : Fin n → ℕ) :
      inner ℂ (S (cartesianCreator i (tensorHermiteMode a))) (B b) =
        inner ℂ (B a) (S (pderiv i (tensorHermiteMode b))) := by
    let up := Function.update a i (a i+1)
    have raise := polynomialCreation_tensorHermiteMode i a (a i)
    rw [Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at raise
    change inner ℂ (S (polynomialCreation i (tensorHermiteMode a))) (B b) = _
    rw [raise,map_smul,mode,inner_smul_left,gram]
    change (starRingEnd ℂ (hermiteStepCoeff (a i)))*(if up=b then 1 else 0) = _
    cases hb : b i with
    | zero =>
      have lower := pderiv_tensorHermiteMode_vacuum i b
      rw [←hb,Function.update_eq_self] at lower
      have distinct : up≠b := by
        intro h
        have atI := congrFun h i
        simp [up,hb] at atI
      simp [distinct,lower]
    | succ k =>
      let down := Function.update b i k
      have lower := pderiv_tensorHermiteMode_succ i b k
      rw [←hb,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at lower
      rw [lower,map_smul,mode,inner_smul_right,gram]
      change _ = hermiteStepCoeff k * (if a=down then 1 else 0)
      have paired : up=b ↔ a=down := by
        constructor
        · intro h
          have same : a i=k := by
            have atI := congrFun h i
            simpa [up,hb] using atI
          funext j
          by_cases ij : j=i
          · subst j; simpa [down] using same
          · simpa [up,down,ij] using congrFun h j
        · intro h
          funext j
          by_cases ij : j=i
          · subst j
            have atI := congrFun h i
            simp [down] at atI
            simp [up,hb,atI]
          · simpa [up,down,ij] using congrFun h j
      by_cases same : up=b
      · have atI := congrFun same i
        have ak : a i=k := by simpa [up,hb] using atI
        simp only [if_pos same, if_pos (paired.mp same), ak]
        simp [hermiteStepCoeff]
      · have diff : a ≠ down := mt paired.mpr same
        simp [same,diff]
  have right (a : Fin n→ℕ) (v : MvPolynomial (Fin n) ℂ) :
      inner ℂ (S (cartesianCreator i (tensorHermiteMode a))) (S v) =
        inner ℂ (S (tensorHermiteMode a)) (S (pderiv i v)) := by
    induction tensorHermiteMode_span_all v using Submodule.span_induction with
    | mem v hv => obtain ⟨b,rfl⟩ := hv; simpa only [mode] using basisPair a b
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
    | smul c x _ hx =>
      rw [show pderiv i (c • x) = c • pderiv i x from (pderiv i).toLinearMap.map_smul c x]
      simp only [map_smul,inner_smul_right,hx]
  induction tensorHermiteMode_span_all p using Submodule.span_induction with
  | mem p hp => obtain ⟨a,rfl⟩ := hp; exact right a q
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,inner_add_left,hx,hy]
  | smul c x _ hx => simp only [map_smul,inner_smul_left,hx]

/-- Each normalized polynomial maps to its original Gaussian field in Lebesgue L².
The number operator for every Hermitian matrix is symmetric for this physical inner product. -/
theorem physical_hermite_number_symmetric :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      Function.Injective S ∧
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ K : Matrix (Fin n) (Fin n) ℂ, K.IsHermitian →
        ∀ p q, inner ℂ (S (shiftedNumber K p)) (S q) = inner ℂ (S p) (S (shiftedNumber K q)) := by
  classical
  intro Z
  obtain ⟨B,original,_⟩ := physical_hermite_l2_basis (n:=n)
  let b := Module.Basis.mk (tensorHermiteMode_linearIndependent («ι»:=Fin n))
    (fun p _ ↦ tensorHermiteMode_span_all p)
  let S := (Finsupp.linearCombination ℂ (fun a ↦ B a)).comp b.repr.toLinearMap
  have independent : Function.Injective (Finsupp.linearCombination ℂ (fun a ↦ B a)) :=
    B.orthonormal.linearIndependent
  have inj : Function.Injective S := independent.comp b.repr.injective
  have mode (a:Fin n→ℕ) : S (tensorHermiteMode a)=B a := by
    have bi : b a=tensorHermiteMode a := by simp [b]
    change Finsupp.linearCombination ℂ (fun a ↦ B a) (b.repr (tensorHermiteMode a))=_
    rw [←bi,b.repr_self]
    simp
  refine ⟨S,inj,?_,?_⟩
  · intro p
    induction tensorHermiteMode_span_all p using Submodule.span_induction with
    | mem p hp => obtain ⟨a,rfl⟩:=hp; rw [mode]; exact original a
    | zero =>
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Model)] with x hx
      simp [hx]
    | add p q _ _ hp hq =>
      rw [map_add]
      filter_upwards [Lp.coeFn_add (S p) (S q),hp,hq] with x hx h₁ h₂
      rw [hx,Pi.add_apply,h₁,h₂,map_add]
      ring
    | smul c p _ hp =>
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (S p),hp] with x hx h
      rw [hx,Pi.smul_apply,smul_eq_mul,h,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
      ring
  · intro K self p q
    have adj := physical_hermite_creation_adjoint B S mode
    have transpose (i j:Fin n) : (starRingEnd ℂ) (K i j) = K j i :=
      congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A j i) self.eq
    have traceReal : (starRingEnd ℂ) K.trace=K.trace := by
      simp only [Matrix.trace,map_sum,Matrix.diag_apply,transpose]
    have pair (i j:Fin n) :
        inner ℂ (S (polynomialCreation j (pderiv i p))) (S q) =
          inner ℂ (S p) (S (polynomialCreation i (pderiv j q))) := by
      rw [show inner ℂ (S (polynomialCreation j (pderiv i p))) (S q)=_ from adj j _ _]
      simpa only [inner_conj_symm] using! (congrArg (starRingEnd ℂ) (adj i (pderiv j q) p)).symm
    simp only [shiftedNumber_apply,map_add,map_smul,map_sum,inner_add_left,inner_add_right,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right,traceReal,transpose,pair]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j ↦
      K j i * inner ℂ (S p) (S (polynomialCreation i (pderiv j q))))]

private theorem eigen_mem_annihilating_poles {A : Type*} [AddCommGroup A] [Module ℂ A]
    (T : Module.End ℂ A) (poles : List ℂ) (x : A) {c : ℂ} (nonzero : x≠0) (eigen : T x = c • x)
    (annihilated : afterPoles T poles x=0) : c∈poles := by
  induction poles with
  | nil => exact (nonzero annihilated).elim
  | cons a rest ih =>
    by_cases same : c=a
    · simp [same]
    apply List.mem_cons_of_mem a
    apply ih
    change afterPoles T rest (x-a⁻¹ • T x)=0 at annihilated
    have nonunit : 1-a⁻¹*c≠0 := by
      by_cases null : a=0
      · simp [null]
      · intro h
        have prod : a⁻¹*c=1 := (sub_eq_zero.mp h).symm
        have canceled := congrArg (fun z : ℂ ↦ a*z) prod
        apply same
        simpa only [←mul_assoc,mul_inv_cancel₀ null,one_mul,mul_one] using canceled
    rw [eigen,smul_smul,show x-(a⁻¹*c) • x=(1-a⁻¹*c) • x from
      by rw [sub_smul,one_smul],map_smul] at annihilated
    exact (smul_eq_zero.mp annihilated).resolve_left nonunit

private theorem physical_finite_symmetric_gap {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] (T : Module.End ℂ X) (symmetric : T.IsSymmetric) (gap : ℝ)
    (positive : 0≤gap) (floors : ∀ value : ℝ, ∀ v : X, v≠0 → T v=(value:ℂ) • v → gap≤|value|)
    (x : X) : gap*‖x‖≤‖T x‖ := by
  classical
  let B:=symmetric.eigenvectorBasis (n:=Module.finrank ℂ X) rfl
  have row (i : Fin (Module.finrank ℂ X)) : gap*‖B.repr x i‖≤‖B.repr (T x) i‖ := by
    have spec:=symmetric.hasEigenvector_eigenvectorBasis (n:=Module.finrank ℂ X) rfl i
    have lower:=floors _ (B i) spec.2 (symmetric.apply_eigenvectorBasis rfl i)
    rw [show B.repr (T x) i=_ from symmetric.eigenvectorBasis_apply_self_apply rfl x i,norm_mul,
      RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right lower (norm_nonneg _)
  have sum : (gap*‖x‖)^2≤‖T x‖^2 := calc
    _=gap^2 * ∑i,‖B.repr x i‖^2 := by
      rw [←PiLp.norm_sq_eq_of_L2 _ _,B.repr.norm_map,mul_pow]
    _≤∑i,‖B.repr (T x) i‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [←mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg positive (norm_nonneg _)) (row i) 2
    _=_ := by rw [←PiLp.norm_sq_eq_of_L2 _ _,B.repr.norm_map]
  nlinarith [norm_nonneg (T x),mul_nonneg positive (norm_nonneg x)]

/-- The inverse polynomial used by the original two Gaussian rows loses precisely the
inverse of its smallest allowed physical pole. The norm is the Fourier-independent
Lebesgue L² norm of the same Cartesian Gaussian polynomial. -/
theorem physical_hermite_original_curl_gap :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ (D₀ : ℕ) (m₀ : ℝ), 0<m₀ → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
        ∀ gap : ℝ, 0<gap →
          (∀ u≤D₀+n,∀ v≤D₀+n, gap≤|((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
            ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) →
          ∀ f∈restrictTotalDegree (Fin n) ℂ D₀,
            m₀*gap*‖S (originalCurlInverse D₀ m₀ U f)‖≤‖S f‖ := by
  classical
  intro Z
  obtain ⟨S,inj,original,symmetric⟩ := physical_hermite_number_symmetric (n:=n)
  refine ⟨S,original,?_⟩
  intro D₀ m₀ hm U gram gap hg floor
  let cut:=restrictTotalDegree (Fin n) ℂ D₀
  haveI : FiniteDimensional ℂ cut := by
    let orders: Set (Fin n→ℕ) := {a | ∑i,a i≤D₀}
    have compactOrders : orders.Finite := (Set.Finite.pi' (fun _ : Fin n ↦ Set.finite_le_nat D₀)).subset
      fun a ha i ↦ (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha
    change FiniteDimensional ℂ (restrictTotalDegree (Fin n) ℂ D₀)
    rw [←tensorHermiteMode_span_totalDegree]
    exact Module.Finite.span_of_finite ℂ (compactOrders.image _)
  let embedding:=S.domRestrict cut
  have embeddingInj : Function.Injective embedding := fun _ _ eqn ↦ Subtype.ext (inj eqn)
  let e:=LinearEquiv.ofInjective embedding embeddingInj
  letI : FiniteDimensional ℂ (LinearMap.range embedding) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let curl:=physicalRowCurl m₀ U
  let restricted:Module.End ℂ cut := curl.restrict (physicalRowCurl_cut m₀ hm.le U D₀)
  let scalar:ℂ := Complex.I*(m₀:ℂ)
  have scalarNe:scalar≠0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
  let reduced:Module.End ℂ cut := scalar⁻¹ • restricted
  let T:Module.End ℂ (LinearMap.range embedding) := (e.toLinearMap.comp reduced).comp e.symm.toLinearMap
  have transport (x:cut) : T (e x)=e (reduced x) := by simp [T]
  have recover (x:cut) : (reduced x).val=shiftedNumber (twoColumnOperator U) x.val := by
    change scalar⁻¹ • physicalRowCurl m₀ U x.val=_
    rw [physicalRowCurl_shiftedNumber _ hm.le,smul_smul]
    change (scalar⁻¹*scalar) • _=_
    rw [inv_mul_cancel₀ scalarNe,one_smul]
  have sym : T.IsSymmetric := by
    intro x y
    obtain ⟨u,rfl⟩:=e.surjective x
    obtain ⟨v,rfl⟩:=e.surjective y
    rw [transport,transport]
    change inner ℂ (S (reduced u).val) (S v.val)=inner ℂ (S u.val) (S (reduced v).val)
    rw [recover,recover]
    exact symmetric _ (twoColumnOperator_isHermitian U) _ _
  let p:=spectralPlus (gramCross U) (gramDet U)
  let q:=spectralMinus (gramCross U) (gramDet U)
  have noPole (i) (hi:i≤D₀+Fintype.card (Fin n)) (j) (hj:j≤D₀+Fintype.card (Fin n)) :
      ((i:ℝ)+1)*p+((j:ℝ)+1)*q≠0 := by
    have paid:=floor i (by simpa using hi) j (by simpa using hj)
    exact abs_pos.mp (hg.trans_le paid)
  have solved:=originalCurlInverse_spec D₀ m₀ hm U gram noPole
  have eigenGap (evalue:ℝ) (v:LinearMap.range embedding) (hn:v≠0) (he:T v=(evalue:ℂ) • v) : gap≤|evalue| := by
    let x:=e.symm v
    have ex:e x=v:=e.apply_symm_apply _
    have xn:x.val≠0:=by
      intro null
      have hzero:x=0:=Subtype.ext null
      exact hn (by rw [←ex,hzero,map_zero])
    have xeq:reduced x=(evalue:ℂ) • x:=e.injective (by rw [←transport,map_smul,ex,he])
    have spec:=congrArg (fun y:cut ↦ scalar • y.val) xeq
    change scalar • (scalar⁻¹ • curl x.val)=scalar • ((evalue:ℂ) • x.val) at spec
    rw [smul_smul,mul_inv_cancel₀ scalarNe,one_smul,smul_smul] at spec
    let poles:=branchPoles (D₀+Fintype.card (Fin n)) m₀ p q
    have annihilated:afterPoles curl poles x.val=0:=by
      have both:=inverseAtPoles_add_error curl poles x.val
      change curl (originalCurlInverse D₀ m₀ U x.val)+afterPoles curl poles x.val=x.val at both
      rw [(solved x.val x.property).2] at both
      exact add_eq_left.mp both
    have found:=eigen_mem_annihilating_poles curl poles x.val xn spec annihilated
    obtain ⟨ij,_,val⟩:=List.mem_map.mp found
    have eqv:((ij.1.val:ℝ)+1)*p+((ij.2.val:ℝ)+1)*q=evalue :=
      Complex.ofReal_injective (mul_left_cancel₀ scalarNe val)
    rw [←eqv]
    exact floor _ (by simpa using Nat.le_of_lt_succ ij.1.isLt) _ (by simpa using Nat.le_of_lt_succ ij.2.isLt)
  intro f hf
  let answer:cut:=⟨originalCurlInverse D₀ m₀ U f,(solved f hf).1⟩
  have cost:=physical_finite_symmetric_gap T sym gap hg.le eigenGap (e answer)
  rw [transport] at cost
  change gap*‖S answer.val‖≤‖S (scalar⁻¹ • curl answer.val)‖ at cost
  rw [show curl answer.val=f from (solved f hf).2,map_smul,norm_smul,norm_inv,
    show ‖scalar‖=m₀ from by simp [scalar,hm.le,abs_of_nonneg hm.le]] at cost
  calc
    _=m₀*(gap*‖S answer.val‖):=by ring
    _≤m₀*(m₀⁻¹*‖S f‖):=mul_le_mul_of_nonneg_left cost hm.le
    _=_:=by rw [←mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]

end PhysicalHermiteCurl

#print axioms physical_hermite_number_symmetric
#print axioms physical_hermite_original_curl_gap

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
