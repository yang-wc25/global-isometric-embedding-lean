import CriticalEmbedding.Convergence.PhysicalReachedSlotOrders
import CriticalEmbedding.Coefficients.PhysicalHermitePrimitive

/-! Deterministic orders at any Gram-positive separated mark. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter MeasureTheory Module LineDeriv MvPolynomial
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexConjugate ComplexOrder Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal LineDeriv
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n



private theorem registered_curl_l2 (U : Matrix (Fin n) (Fin 2) ℂ)
    (definite : (twoColumnGram U).PosDef) (ε₀ : ℝ) (positive : 0 < ε₀)
    (negative : spectralMinus (gramCross U) (gramDet U) < 0)
    (separated : ∀ a b : ℕ,
      |spectralMinus (gramCross U) (gramDet U)| * ε₀ / ((a:ℝ)+1)^2 ≤
        |((a:ℝ)+1)*spectralPlus (gramCross U) (gramDet U) +
          ((b:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) :
    let minus := spectralMinus (gramCross U) (gramDet U)
    let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ D₀ : ℕ, ∀ m₀ : ℝ, 0<m₀ → ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree≤D₀ →
        let solution:=originalCurlInverse D₀ m₀ U f
        physicalRowCurl m₀ U solution=f ∧
          ‖S solution‖ ≤ (((D₀+n:ℕ):ℝ)+1)^2 / (m₀*(|minus| * ε₀))*‖S f‖ := by
  classical
  intro minus Z
  obtain ⟨S,original,cost⟩:=physical_hermite_original_curl_gap (n:=n)
  refine ⟨S,original,?_⟩
  have strict : 0 < |minus| * ε₀ := mul_pos (abs_pos.mpr negative.ne) positive
  intro D₀ m₀ hm f hf solution
  let H:=(((D₀+n:ℕ):ℝ)+1)^2
  have hH:0<H:=by dsimp [H]; positivity
  let gap:=|minus| * ε₀/H
  have gapPos:0<gap:=div_pos strict hH
  have reserve (i) (hi:i≤D₀+n) (l) (_:l≤D₀+n) :
      gap≤|((i:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+((l:ℝ)+1)*minus| := by
    have base: (i:ℝ)+1 ≤ ((D₀+n:ℕ):ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi 1
    have denom : ((i:ℝ)+1)^2≤H := pow_le_pow_left₀ (by positivity) base 2
    exact (div_le_div_of_nonneg_left strict.le (by positivity) denom).trans (separated i l)
  have paid:=cost D₀ m₀ hm U definite gap gapPos reserve f ((mem_restrictTotalDegree _ _ _).mpr hf)
  have exactSolution:=originalCurlInverse_spec D₀ m₀ hm U definite
    (fun i hi l hl ↦ abs_pos.mp (gapPos.trans_le (reserve i (by simpa using hi) l (by simpa using hl))))
    f ((mem_restrictTotalDegree _ _ _).mpr hf)
  refine ⟨exactSolution.2,?_⟩
  have divBound: ‖S solution‖ ≤ ‖S f‖ / (m₀*gap) :=
    (le_div_iff₀ (mul_pos hm gapPos)).mpr ((mul_comm _ _).trans_le paid)
  calc
    ‖S solution‖ ≤ ‖S f‖/(m₀*gap) := divBound
    _=H/(m₀*(|minus| * ε₀))*‖S f‖ := by dsimp only [gap]; field_simp [hm.ne',strict.ne',hH.ne'] <;> ring

theorem registered_curl_rectangle :
    ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ (m : ℝ), 0<m → ∀ (U : Matrix (Fin n) (Fin 2) ℂ), (twoColumnGram U).PosDef →
      ∀ (ε : ℝ), 0<ε → spectralMinus (gramCross U) (gramDet U)<0 →
      (∀ a b : ℕ, |spectralMinus (gramCross U) (gramDet U)| * ε/((a:ℝ)+1)^2 ≤
         |((a:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
          ((b:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) →
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ f : SchwartzMap Model ℂ, ∃ u : SchwartzMap Model ℂ, physicalSchwartzRowCurl m U u = f ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l u ≤
            C k l/gap*((hermiteSlot n 2 k l).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
  let Z₀ := ((Z⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,_,model,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((model (tensorHermiteMode α)).trans (original α).symm)
  choose R hR read using (fun k l ↦ physical_cut_seminorm_price B S same k l)
  choose H hH source using (fun (k l : ℕ) ↦
    registered_offset_occupation_price (n:=n) (n+(n+k+l)+2))
  refine ⟨fun k l ↦ ‖Z₀‖*R k l*(n+1 : ℝ)^2*H k l,fun k l ↦ by
    have := hR k l
    have := hH k l
    positivity,?_⟩
  intro m hm U gram ε hε negative separated gap f
  have gapPositive : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr negative.ne) hε)
  obtain ⟨S₁,model₁,invert⟩ := registered_curl_l2 U gram ε hε negative separated
  have equalS : S₁ = S := LinearMap.ext (fun p ↦ Lp.ext ((model₁ p).trans (model p).symm))
  rw [equalS] at invert
  let inverse := fun α : Fin n → ℕ ↦ originalCurlInverse (∑ i,α i) m U (tensorHermiteMode α)
  let coef := fun α : Fin n → ℕ ↦ Z₀*B.repr (f.toLp 2 volume) α
  let piece := fun α ↦ coef α • physicalGaussianMode (inverse α)
  have grade (α : Fin n → ℕ) : tensorHermiteMode α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) := by
    rw [← tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨α,by simp,rfl⟩
  have degree (α : Fin n → ℕ) : inverse α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grade α)
  have solve (α : Fin n → ℕ) : physicalRowCurl m U (inverse α) = tensorHermiteMode α ∧
      ‖S (inverse α)‖ ≤ (n+1 : ℝ)^2/gap*physicalOccupationHeight α^2 := by
    obtain ⟨eq,bill⟩ := invert (∑ i,α i) m hm (tensorHermiteMode α)
      ((mem_restrictTotalDegree _ _ _).mp (grade α))
    rw [same,B.orthonormal.norm_eq_one,mul_one] at bill
    have height : (((∑ i,α i)+n : ℕ) : ℝ)+1 ≤ ((n : ℝ)+1)*physicalOccupationHeight α := by
      dsimp [physicalOccupationHeight]; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ ∑ i,(α i:ℝ) by positivity)]
    refine ⟨eq,bill.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) height 2)
      gapPositive.le).trans_eq ?_)⟩
    rw [mul_pow]; ring
  have major (k' l' : ℕ) (E : ℝ) (hE : 0 ≤ E)
      (bound : ∀ N : ℕ, ∀ p : MvPolynomial (Fin n) ℂ, p ∈ restrictTotalDegree (Fin n) ℂ N →
        SchwartzMap.seminorm ℂ k' l' (physicalGaussianMode p) ≤ E*((N : ℝ)+1)^(n+(n+k'+l'))*‖S p‖)
      (α : Fin n → ℕ) :
      SchwartzMap.seminorm ℂ k' l' (piece α) ≤
        (‖Z₀‖*E*((n+1 : ℝ)^2/gap)) *
          (‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^(n+(n+k'+l')+2)) := by
    have point := bound _ _ (degree α)
    have height : (((∑ i,α i : ℕ) : ℝ)+1) = physicalOccupationHeight α := by
      simp [physicalOccupationHeight,add_comm]
    rw [height] at point
    change SchwartzMap.seminorm ℂ k' l' (coef α • physicalGaussianMode (inverse α)) ≤ _
    rw [map_smul_eq_mul,show ‖coef α‖ = _ from norm_mul Z₀ (B.repr (f.toLp 2 volume) α)]
    apply (mul_le_mul_of_nonneg_left (point.trans (mul_le_mul_of_nonneg_left (solve α).2
      (mul_nonneg hE (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)))) (by positivity)).trans_eq
    rw [pow_add]; ring
  have rapid (q : ℕ) := physical_source_weighted_l1 B f
    (fun v ↦ by obtain ⟨g,h,_⟩ := weighted f v; exact ⟨g,h⟩) q
  have summed (k' l' : ℕ) : Summable (fun α ↦ SchwartzMap.seminorm ℂ k' l' (piece α)) := by
    obtain ⟨E,hE,price⟩ := physical_cut_seminorm_price B S same k' l'
    exact ((rapid _).mul_left _).of_nonneg_of_le (fun _ ↦ apply_nonneg _ _) (major k' l' E hE price)
  obtain ⟨u,has,sem⟩ := physical_schwartz_hasSum piece summed
  refine ⟨u,?_,?_⟩
  · let proj := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)
    have basis (α : Fin n → ℕ) : proj (Z₀ • physicalCartesianMode α) = B α := by
      apply Lp.ext
      filter_upwards [(Z₀ • physicalCartesianMode α).coeFn_toLp 2 volume,original α] with x hx h
      change ((Z₀ • physicalCartesianMode α).toLp 2 volume) x = B α x
      rw [hx,h]
      simp [Z₀,Z,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
    have each (α : Fin n → ℕ) : proj (physicalSchwartzRowCurl m U (piece α)) =
        B.repr (f.toLp 2 volume) α • B α := by
      change proj (physicalSchwartzRowCurl m U (coef α • physicalGaussianMode (inverse α))) = _
      rw [map_smul,physicalSchwartzRowCurl_mode,(solve α).1,← basis]
      simp only [map_smul,smul_smul]
      dsimp only [coef]; rw [mul_comm]
    have pass := (has.mapL (physicalSchwartzRowCurl m U)).mapL proj
    simp only [each] at pass
    exact SchwartzMap.injective_toLp 2 volume (pass.unique (B.hasSum_repr (f.toLp 2 volume)))
  · intro k l
    let E := ‖Z₀‖*R k l*((n+1 : ℝ)^2/gap)
    have nonneg : 0 ≤ E := by have := hR k l; dsimp [E]; positivity
    have compare := (summed k l).tsum_le_tsum (major k l (R k l) (hR k l) (read k l)) ((rapid _).mul_left E)
    apply (sem k l).trans (compare.trans ?_)
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (source k l B original f) nonneg).trans_eq (by dsimp only [E,slotRect,hermiteSlot]; ring)

theorem registered_primitive_rectangle :
    ∃ C : ℕ → ℕ → ℝ, (∀ w j, 0 ≤ C w j) ∧
      ∀ (m : ℝ), 0 < m → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
      ∀ h : Fin 2 → SchwartzMap Model ℂ,
        physicalSchwartzRow m (U.col 0) false (h 1) = physicalSchwartzRow m (U.col 1) false (h 0) →
        ∃ X : SchwartzMap Model ℂ, (∀ i, physicalSchwartzRow m (U.col i) false X = h i) ∧
          ∀ w j, SchwartzMap.seminorm ℂ w j X ≤
            C w j * ordinaryPrimitiveGramPrice m U *
              ∑ i : Fin 2, ((hermiteSlot n 0 w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (h i) := by
  classical
  let Z := (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,inj,actual,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((actual (tensorHermiteMode α)).trans (original α).symm)
  choose R hR shell using (fun w j ↦ physical_cut_seminorm_price B S same w j)
  choose H hH source using (fun (w j : ℕ) ↦
    registered_offset_occupation_price (n:=n) (n+(n+w+j)))
  refine ⟨fun w j ↦ R w j*(2:ℝ)^(n+(n+w+j))*‖Z‖*H w j,fun w j ↦ by
    have := hR w j
    have := hH w j
    positivity,?_⟩
  intro m hm U gram h compatible
  obtain ⟨X,read,_,paid⟩ := physical_schwartz_closed_row_primitive_measured B S inj original actual
    (fun f v ↦ by obtain ⟨g,hg,_⟩ := weighted f v; exact ⟨g,hg⟩) m hm U gram h compatible
  refine ⟨X,read,?_⟩
  intro w j
  have gramFee : 0 ≤ ordinaryPrimitiveGramPrice m U := by
    dsimp [ordinaryPrimitiveGramPrice]; positivity
  have nonneg : 0 ≤ R w j*(2:ℝ)^(n+(n+w+j))*ordinaryPrimitiveGramPrice m U*‖Z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hR w j) (by positivity)) gramFee) (norm_nonneg _)
  have rows := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _ ↦ source w j B original (h i))
  apply (paid w j (R w j) (hR w j) (shell w j)).trans
    ((mul_le_mul_of_nonneg_left rows nonneg).trans_eq ?_)
  rw [← Finset.mul_sum]
  simp only [slotRect,hermiteSlot,Nat.add_zero] <;> ring

/-- Size of the two original creation and annihilation rows in Cartesian coordinates. -/
def registeredPhysicalRowPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (2*m) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖

private theorem registered_row_rectangle (s : Finset (ℕ × ℕ)) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) (j : Fin 2) (adj : Bool) (f : SchwartzMap Model ℂ),
        (s.sup (schwartzSeminormFamily ℂ Model ℂ)) (physicalSchwartzRow m (U.col j) adj f) ≤
          registeredPhysicalRowPrice m U*A*((movedSlot s).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let p := s.sup (schwartzSeminormFamily ℂ Model ℂ)
  let r := movedSlot s
  obtain ⟨A,hA,cost⟩ := registered_move_price n (s.sup Prod.fst) (s.sup Prod.snd)
  have inc : s ⊆ Finset.Iic (s.sup Prod.fst, s.sup Prod.snd) := by
    intro i hi
    exact Finset.mem_Iic.mpr ⟨Finset.le_sup (f:=Prod.fst) hi,Finset.le_sup (f:=Prod.snd) hi⟩
  let T := fun (b : Bool) (i : Fin n) ↦
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ)/2)
    let d := lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1 : ℝ))
    if b then X-d else X+d
  refine ⟨A,hA,?_⟩
  intro m U j adj f
  let coef₁ := fun k : Fin n ↦ if adj then starRingEnd ℂ (U k j) else U k j
  have factor (k : Fin n) : ‖coef₁ k‖ = ‖U k j‖ := by cases adj <;> simp [coef₁]
  have eqn : physicalSchwartzRow m (U.col j) adj f =
      (Real.sqrt (2*m) : ℂ) • ∑ k : Fin n, coef₁ k • T adj k f := by
    cases adj <;> simp [physicalSchwartzRow,coef₁,T,ContinuousLinearMap.sum_apply,Matrix.col]
  let H := (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have component (k : Fin n) : p (T adj k f) ≤ A*H := by
    have same : T adj k f = registered_move adj k f := by cases adj <;> rfl
    rw [same]
    have hp : p ≤ slotRect n (s.sup Prod.fst) (s.sup Prod.snd) := Finset.sup_mono inc
    exact (hp _).trans (cost adj k f)
  have all : (∑ k : Fin n, ‖U k j‖) ≤ ∑ a : Fin 2, ∑ k : Fin n, ‖U k a‖ :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (U k a)) (Finset.mem_univ j)
  change p _ ≤ _
  rw [eqn,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, p (coef₁ k • T adj k f) :=
      mul_le_mul_of_nonneg_left (Finset.map_sum_le_sum p _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, ‖U k j‖*((A : ℝ)*H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        rw [map_smul_eq_mul,factor]
        exact mul_le_mul_of_nonneg_left (component k) (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (2*m)*(∑ a : Fin 2,∑ k : Fin n,‖U k a‖))*((A : ℝ)*H) := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right all
        (mul_nonneg hA (apply_nonneg _ _))) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [registeredPhysicalRowPrice,H]; ring


theorem registered_collect_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u f : SchwartzMap Model ℂ) (c : ℝ), 0 ≤ c →
        (∀ w j, SchwartzMap.seminorm ℂ w j u ≤
          C w j*c*((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) f) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) u ≤
          K*c*((out.biUnion fun q ↦ s q.1 q.2).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out,C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨K,hK,?_⟩
  intro u f c hc bound
  apply Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hK hc) (apply_nonneg _ _))
  intro i hi
  have hr : s i.1 i.2 ⊆ r := Finset.subset_biUnion_of_mem (fun q : ℕ × ℕ ↦ s q.1 q.2) hi
  have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
  exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hc)
    ((Finset.sup_mono hr : (s i.1 i.2).sup (schwartzSeminormFamily ℂ Model ℂ) ≤
      r.sup (schwartzSeminormFamily ℂ Model ℂ)) f) (apply_nonneg _ _) (mul_nonneg hK hc))

theorem registered_pair_rectangle :
    ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ (m : ℝ), 0<m → ∀ (U : Matrix (Fin n) (Fin 2) ℂ), (twoColumnGram U).PosDef →
      ∀ (ε : ℝ), 0<ε → spectralMinus (gramCross U) (gramDet U)<0 →
      (∀ a b : ℕ, |spectralMinus (gramCross U) (gramDet U)| * ε/((a:ℝ)+1)^2 ≤
         |((a:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
          ((b:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) →
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ X Y : SchwartzMap Model ℂ,
          (∀ i, physicalSchwartzRow m (U.col i) false X - physicalSchwartzRow m (U.col i) true Y = g i) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l X + SchwartzMap.seminorm ℂ k l Y ≤
            C k l*(1+ordinaryPrimitiveGramPrice m U)*(1+registeredPhysicalRowPrice m U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((pairedSlot n k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let sx := hermiteSlot n 0
  let sy := hermiteSlot n 2
  obtain ⟨cx,hx,primitive⟩ := registered_primitive_rectangle (n:=n)
  obtain ⟨cy,hy,curl⟩ := registered_curl_rectangle (n:=n)
  let ra := fun k l ↦ movedSlot (sx k l)
  choose ca hca adj using (fun k l ↦ registered_row_rectangle (n:=n) (sx k l))
  let out := fun k l ↦ insert (k,l) (ra k l)
  let rc := fun k l ↦ (out k l).biUnion fun i ↦ sy i.1 i.2
  choose cc hcc collect using (fun k l ↦ registered_collect_rectangle (n:=n) sy cy hy (out k l))
  let rd := fun k l ↦ movedSlot (rc k l)
  choose cd hcd deriv using (fun k l ↦ registered_row_rectangle (n:=n) (rc k l))
  let rect := fun k l ↦ sx k l ∪ rd k l
  let C := fun k l ↦ cx k l*(1+2*ca k l*cc k l*cd k l)+cc k l*cd k l
  refine ⟨C,fun k l ↦ by
    have := hx k l; have := hca k l; have := hcc k l; have := hcd k l
    dsimp only [C]; positivity,?_⟩
  intro m hm U gram ε hε negative separated gap g
  have gapPos : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr negative.ne) hε)
  let down := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) false
  let up := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) true
  let f := down 0 (g 1) - down 1 (g 0)
  obtain ⟨Y,hY,yCost⟩ := curl m hm U gram ε hε negative separated f
  change down 1 (up 0 Y) - down 0 (up 1 Y) = down 0 (g 1) - down 1 (g 0) at hY
  let h := fun i : Fin 2 ↦ g i + up i Y
  have closed : down 0 (h 1) = down 1 (h 0) := by
    dsimp only [h]; rw [map_add,map_add]
    simpa only [add_comm,add_left_comm,add_assoc] using (sub_eq_sub_iff_add_eq_add.mp hY).symm
  obtain ⟨X,hX,xCost⟩ := primitive m hm U gram h closed
  refine ⟨X,Y,fun i ↦ by rw [hX i]; exact add_sub_cancel_right _ _,?_⟩
  intro k l
  let L := registeredPhysicalRowPrice m U
  let G := ordinaryPrimitiveGramPrice m U
  let total := ∑ i : Fin 2, ((rect k l).sup p) (g i)
  let coeff := cc k l*gap⁻¹*(L*cd k l)
  have hL : 0 ≤ L := by dsimp only [L,registeredPhysicalRowPrice]; positivity
  have hG : 0 ≤ G := by dsimp only [G,ordinaryPrimitiveGramPrice]; positivity
  have hg : 0 ≤ gap⁻¹ := inv_nonneg.mpr gapPos.le
  have ht : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  have hd (i : Fin 2) : ((rd k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_right : (rd k l).sup p ≤ (rect k l).sup p) (g i)
  have hs (i : Fin 2) : ((sx k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_left : (sx k l).sup p ≤ (rect k l).sup p) (g i)
  have fCost : ((rc k l).sup p) f ≤ (L*cd k l)*total := by
    apply (map_sub_le_add ((rc k l).sup p) (down 0 (g 1)) (down 1 (g 0))).trans
    have row (i j : Fin 2) : ((rc k l).sup p) (down i (g j)) ≤ L*cd k l*((rect k l).sup p) (g j) :=
      (deriv k l m U i false (g j)).trans (mul_le_mul_of_nonneg_left (hd j) (mul_nonneg hL (hcd k l)))
    apply (add_le_add (row 0 1) (row 1 0)).trans_eq
    dsimp only [total]; rw [Fin.sum_univ_two]; ring
  have yPaid : ((out k l).sup p) Y ≤ coeff*total := by
    apply (collect k l Y f gap⁻¹ hg (fun a b ↦ by simpa only [div_eq_mul_inv] using yCost a b)).trans
    apply (mul_le_mul_of_nonneg_left fCost (mul_nonneg (hcc k l) hg)).trans_eq
    dsimp only [coeff]; ring
  have yRead : SchwartzMap.seminorm ℂ k l Y ≤ coeff*total :=
    (Seminorm.le_finset_sup_apply (p:=p) (Finset.mem_insert_self (k,l) (ra k l))).trans yPaid
  have yAdj : ((ra k l).sup p) Y ≤ coeff*total :=
    ((Finset.sup_mono (Finset.subset_insert _ _) : (ra k l).sup p ≤ (out k l).sup p) Y).trans yPaid
  have hCost (i : Fin 2) : ((sx k l).sup p) (h i) ≤ ((rect k l).sup p) (g i)+
      L*ca k l*(coeff*total) := (map_add_le_add _ _ _).trans
    (add_le_add (hs i) ((adj k l m U i true Y).trans
      (mul_le_mul_of_nonneg_left yAdj (mul_nonneg hL (hca k l)))))
  have both : (∑ i : Fin 2,((sx k l).sup p) (h i)) ≤ (1+2*(L*ca k l)*coeff)*total := by
    apply (Finset.sum_le_sum (fun (i : Fin 2) _ ↦ hCost i)).trans_eq
    rw [Finset.sum_add_distrib]
    change total + (∑ _ : Fin 2, L*ca k l*(coeff*total)) = _
    rw [Fin.sum_univ_two]; ring
  have xBound := (xCost k l).trans (mul_le_mul_of_nonneg_left both (mul_nonneg (hx k l) hG))
  apply (add_le_add xBound yRead).trans
  calc
    _ = (cx k l*G*(1+2*(L*ca k l)*coeff)+coeff)*total := by ring
    _ ≤ C k l*(1+G)*(1+L)^2*(1+gap⁻¹)*total := by
      apply mul_le_mul_of_nonneg_right _ ht
      have hx₀ := hx k l
      have ha₀ := hca k l
      have hc₀ := hcc k l
      have hd₀ := hcd k l
      apply sub_nonneg.mp
      dsimp only [C,coeff]
      ring_nf
      positivity

#print axioms registered_curl_rectangle
#print axioms registered_primitive_rectangle
#print axioms registered_pair_rectangle
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
