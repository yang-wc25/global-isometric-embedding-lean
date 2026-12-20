import CriticalEmbedding.Coefficients.NativePureOrdinaryRows

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
variable {qFrame : ℕ} {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
open IsManifold
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section PhysicalPureSymbolExpansion

open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv ComplexConjugate ComplexOrder MatrixOrder

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

open MeasureTheory MvPolynomial
open scoped ENNReal
private def physicalOffsetOscillator :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  ContinuousLinearMap.id ℂ _ + ∑ i : Fin n,
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ)/2)
    let V := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (axisₛ i)
    (X-V).comp (X+V)

private theorem physicalOffsetOscillator_apply (f : SchwartzMap Model ℂ) :
    physicalOffsetOscillator f = physicalShiftedOscillator f := by
  simp only [physicalOffsetOscillator,physicalShiftedOscillator,_root_.add_apply,
    ContinuousLinearMap.id_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply]
  rfl

/-- A finite set of input Schwartz seminorms pays the weighted occupation
sum. The set and the constant are fixed before choosing the physical
Hermite basis or the incoming source. -/
theorem exists_physical_offset_occupation_price (Q : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : HilbertBasis (Fin n → ℕ) ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model)),
      let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
      (∀ α, (B α : Model → ℂ) =ᵐ[volume] fun x ↦ ((Z⁻¹ : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (tensorHermiteMode α) * (Real.exp (-‖x‖^2/4) : ℂ)) →
      ∀ f : SchwartzMap Model ℂ,
        ∑' α : Fin n → ℕ, ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤
          C*(s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let T := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Model)).comp
    (physicalOffsetOscillator (n:=n) ^ (Q+2*n))
  let semin := (normSeminorm ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure Model))).comp T.toLinearMap
  have continuous : Continuous semin := continuous_norm.comp T.continuous
  obtain ⟨s,C,_,paid⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) semin continuous
  let weights := fun a : Fin n → ℕ ↦ (physicalOccupationHeight a^(2*n))⁻¹
  have nonneg (a : Fin n → ℕ) : 0 ≤ weights a := by
    exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  have sumWeights := occupation_summable_inverse_height (n:=n)
  refine ⟨s,(C : ℝ)*(∑' a,weights a),mul_nonneg C.property (tsum_nonneg nonneg),?_⟩
  intro B Z original f
  have read (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr (u.toLp 2 volume) α = ((Z⁻¹ : ℝ) : ℂ) *
        physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) u := by
    rw [B.repr_apply_apply,MeasureTheory.L2.inner_def,physicalIntegralPair_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α,u.coeFn_toLp 2 volume] with x hx hu
    rw [hx,hu]
    simp only [physicalGaussianMode_apply,physicalPolynomialValue,RCLike.inner_apply,map_mul,
      Complex.conj_ofReal,physical_hermite_eval_conj]
    ring
  have step (α : Fin n → ℕ) (u : SchwartzMap Model ℂ) :
      B.repr ((physicalOffsetOscillator u).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ) * B.repr (u.toLp 2 volume) α := by
    rw [physicalOffsetOscillator_apply,read,read,physicalIntegralPair_number]
    ring
  have powers (J : ℕ) (α : Fin n → ℕ) :
      B.repr (((physicalOffsetOscillator (n:=n) ^ J) f).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ)^J * B.repr (f.toLp 2 volume) α := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,step,ih,pow_succ]
      ring
  have major (α : Fin n → ℕ) :
      ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤ ‖T f‖*weights α := by
    have height := zero_lt_one.trans_le (physicalOccupationHeight_one α)
    have coeff : ‖B.repr (T f) α‖ ≤ ‖T f‖ := by
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (B.repr (T f)) α
    change ‖B.repr (((physicalOffsetOscillator (n:=n)^(Q+2*n)) f).toLp 2 volume) α‖ ≤ ‖T f‖ at coeff
    rw [powers,norm_mul,norm_pow] at coeff
    have base : ‖((1+∑ i,α i : ℕ) : ℂ)‖ = physicalOccupationHeight α := by
      simp only [Complex.norm_natCast,physicalOccupationHeight,Nat.cast_add,Nat.cast_sum,Nat.cast_one]
    rw [base,pow_add] at coeff
    change _ ≤ ‖T f‖ * (physicalOccupationHeight α ^ (2*n))⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos height _)]
    linarith only [coeff]
  have series := (sumWeights.mul_left ‖T f‖).of_nonneg_of_le
    (fun α ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)) major
  have fee : ‖T f‖ ≤ (C : ℝ)*(s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := paid f
  calc
    _ ≤ ∑' α, ‖T f‖*weights α := series.tsum_le_tsum major (sumWeights.mul_left _)
    _ = ‖T f‖ * ∑' α,weights α := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_right fee (tsum_nonneg nonneg)).trans_eq (by ring)

/-- The selected material curl has a right inverse whose fixed output
seminorm is paid by finitely many source seminorms. The only mark-dependent
denominator is its measured spectral separation and minus eigenvalue. -/
theorem exists_selected_ordinary_curl_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| *ε)
        ∀ f : SchwartzMap Model ℂ, ∃ u : SchwartzMap Model ℂ, physicalSchwartzRowCurl m U u = f ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l u ≤
            C k l/gap*((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
  let Z₀ := ((Z⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,_,model,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((model (tensorHermiteMode α)).trans (original α).symm)
  choose R hR read using (fun k l ↦ physical_cut_seminorm_price B S same k l)
  choose s H hH source using (fun (k l : ℕ) ↦
    exists_physical_offset_occupation_price (n:=n) (n+(n+k+l)+2))
  refine ⟨s,fun k l ↦ ‖Z₀‖*R k l*(n+1 : ℝ)^2*H k l,fun k l ↦ by
    have := hR k l
    have := hH k l
    positivity,?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap f
  have gapPositive : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.pure_draw_transport j z hz t hε selected).1.ne) hε)
  obtain ⟨S₁,model₁,invert⟩ := P.pure_draw_curl_l2 j z hz t hε selected
  have equalS : S₁ = S := LinearMap.ext (fun p ↦ Lp.ext ((model₁ p).trans (model p).symm))
  rw [equalS] at invert
  let inverse := fun α : Fin n → ℕ ↦ originalCurlInverse (∑ i,α i) m U (tensorHermiteMode α)
  let coef := fun α : Fin n → ℕ ↦ Z₀*B.repr (f.toLp 2 volume) α
  let piece := fun α ↦ coef α • physicalGaussianMode (inverse α)
  have grade (α : Fin n → ℕ) : tensorHermiteMode α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) := by
    rw [← tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨α,Set.mem_setOf.mpr le_rfl,rfl⟩
  have degree (α : Fin n → ℕ) : inverse α ∈ restrictTotalDegree (Fin n) ℂ (∑ i,α i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grade α)
  have solve (α : Fin n → ℕ) : physicalRowCurl m U (inverse α) = tensorHermiteMode α ∧
      ‖S (inverse α)‖ ≤ (n+1 : ℝ)^2/gap*physicalOccupationHeight α^2 := by
    obtain ⟨eq,bill⟩ := invert (∑ i,α i) m hm (tensorHermiteMode α)
      ((mem_restrictTotalDegree _ _ _).mp (grade α))
    rw [same,B.orthonormal.norm_eq_one,mul_one] at bill
    have height : (((∑ i,α i)+n : ℕ) : ℝ)+1 ≤ ((n : ℝ)+1)*physicalOccupationHeight α := by
      dsimp [physicalOccupationHeight]; push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (α:=ℝ) (α i))]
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
      change ((Z₀ • physicalCartesianMode α).toLp 2 volume : Model → ℂ) x = _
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
    exact (mul_le_mul_of_nonneg_left (source k l B original f) nonneg).trans_eq (by dsimp [E]; ring)

/-- The two input rows are measured on a finite set of Cartesian seminorms fixed
before the two columns, oscillator frequency, and input fields are chosen. -/
theorem exists_ordinary_closed_primitive_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ w j, 0 ≤ C w j) ∧
      ∀ (m : ℝ), 0 < m → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
      ∀ h : Fin 2 → SchwartzMap Model ℂ,
        physicalSchwartzRow m (U.col 0) false (h 1) = physicalSchwartzRow m (U.col 1) false (h 0) →
        ∃ X : SchwartzMap Model ℂ, (∀ i, physicalSchwartzRow m (U.col i) false X = h i) ∧
          ∀ w j, SchwartzMap.seminorm ℂ w j X ≤
            C w j * ordinaryPrimitiveGramPrice m U *
              ∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (h i) := by
  classical
  let Z := (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹ : ℝ) : ℂ)
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,inj,actual,_⟩ := physical_hermite_number_symmetric (n:=n)
  have same (α : Fin n → ℕ) : S (tensorHermiteMode α) = B α :=
    Lp.ext ((actual (tensorHermiteMode α)).trans (original α).symm)
  choose R hR shell using (fun w j ↦ physical_cut_seminorm_price B S same w j)
  choose s H hH source using (fun (w j : ℕ) ↦
    exists_physical_offset_occupation_price (n:=n) (n+(n+w+j)))
  refine ⟨s,fun w j ↦ R w j*(2:ℝ)^(n+(n+w+j))*‖Z‖*H w j,fun w j ↦ by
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
  ring

/-- Size of the two original creation and annihilation rows in Cartesian coordinates. -/
def ordinaryPhysicalRowPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (2*m) * ∑ j : Fin 2, ∑ i : Fin n, ‖U i j‖

private theorem ordinary_physical_row_rectangle (s : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ A : ℝ, 0 ≤ A ∧
      ∀ (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) (j : Fin 2) (adj : Bool) (f : SchwartzMap Model ℂ),
        (s.sup (schwartzSeminormFamily ℂ Model ℂ)) (physicalSchwartzRow m (U.col j) adj f) ≤
          ordinaryPhysicalRowPrice m U*A*(r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let p := s.sup (schwartzSeminormFamily ℂ Model ℂ)
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ ↦
    (schwartz_withSeminorms ℂ Model ℂ).continuous_seminorm i
  let T := fun (b : Bool) (i : Fin n) ↦
    let X := SchwartzMap.smulLeftCLM ℂ (fun x : Model ↦ (x i : ℂ)/2)
    let d := LineDeriv.lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1 : ℝ))
    if b then X-d else X+d
  let q := (Finset.univ : Finset (Bool × Fin n)).sup
    (fun a ↦ p.comp (T a.1 a.2).toLinearMap)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun a _ ↦ hp.comp (T a.1 a.2).continuous
  obtain ⟨r,A,_,cost⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Model ℂ) q hq
  refine ⟨r,A,A.property,?_⟩
  intro m U j adj f
  let lam₁ := fun k : Fin n ↦ if adj then starRingEnd ℂ (U k j) else U k j
  have factor (k : Fin n) : ‖lam₁ k‖ = ‖U k j‖ := by cases adj <;> simp [lam₁]
  have eqn : physicalSchwartzRow m (U.col j) adj f =
      (Real.sqrt (2*m) : ℂ) • ∑ k : Fin n, lam₁ k • T adj k f := by
    cases adj <;> simp [physicalSchwartzRow,lam₁,T,_root_.sum_apply,Matrix.col,LineDeriv.lineDerivOpCLM_apply]
  have component (k : Fin n) : p (T adj k f) ≤ q f :=
    Seminorm.le_finset_sup_apply (p:=fun a : Bool × Fin n ↦ p.comp (T a.1 a.2).toLinearMap)
      (i:=(adj,k)) (Finset.mem_univ _)
  let H := (r.sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have price : q f ≤ (A : ℝ)*H := cost f
  have all : (∑ k : Fin n, ‖U k j‖) ≤ ∑ a : Fin 2, ∑ k : Fin n, ‖U k a‖ :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (U k a)) (Finset.mem_univ j)
  change p _ ≤ _
  rw [eqn,map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, p (lam₁ k • T adj k f) :=
      mul_le_mul_of_nonneg_left (Finset.map_sum_le_sum p _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2*m)*∑ k : Fin n, ‖U k j‖*((A : ℝ)*H) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
        rw [map_smul_eq_mul,factor]
        exact mul_le_mul_of_nonneg_left ((component k).trans price) (norm_nonneg _)) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt (2*m)*(∑ a : Fin 2,∑ k : Fin n,‖U k a‖))*((A : ℝ)*H) := by
      rw [← Finset.sum_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right all
        (mul_nonneg A.property (apply_nonneg _ _))) (Real.sqrt_nonneg _)
    _ = _ := by dsimp only [ordinaryPhysicalRowPrice,H]; ring

private theorem ordinary_collect_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u f : SchwartzMap Model ℂ) (c : ℝ), 0 ≤ c →
        (∀ w j, SchwartzMap.seminorm ℂ w j u ≤
          C w j*c*((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) f) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) u ≤
          K*c*(r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out,C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r,K,hK,?_⟩
  intro u f c hc bound
  apply Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hK hc) (apply_nonneg _ _))
  intro i hi
  have hr : s i.1 i.2 ⊆ r := Finset.subset_biUnion_of_mem (fun q ↦ s q.1 q.2) hi
  have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
  exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hc)
    ((Finset.sup_mono hr : (s i.1 i.2).sup (schwartzSeminormFamily ℂ Model ℂ) ≤
      r.sup (schwartzSeminormFamily ℂ Model ℂ)) f) (apply_nonneg _ _) (mul_nonneg hK hc))

/-- Both rows of the selected physical Hermite equation admit one common
Schwartz solution pair. The derivative orders and constants are chosen before
the sheet, its mark, and the two input fields. -/
theorem exists_selected_ordinary_pair_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| *ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ X Y : SchwartzMap Model ℂ,
          (∀ i, physicalSchwartzRow m (U.col i) false X - physicalSchwartzRow m (U.col i) true Y = g i) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l X + SchwartzMap.seminorm ℂ k l Y ≤
            C k l*(1+ordinaryPrimitiveGramPrice m U)*(1+ordinaryPhysicalRowPrice m U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  obtain ⟨sx,cx,hx,primitive⟩ := exists_ordinary_closed_primitive_rectangle (n:=n)
  obtain ⟨sy,cy,hy,curl⟩ := exists_selected_ordinary_curl_rectangle (n:=n) (M:=M) (qFrame:=qFrame) (Vg:=Vg)
  choose ra ca hca adj using (fun k l ↦ ordinary_physical_row_rectangle (n:=n) (sx k l))
  let out := fun k l ↦ insert (k,l) (ra k l)
  choose rc cc hcc collect using (fun k l ↦ ordinary_collect_rectangle (n:=n) sy cy hy (out k l))
  choose rd cd hcd deriv using (fun k l ↦ ordinary_physical_row_rectangle (n:=n) (rc k l))
  let rect := fun k l ↦ sx k l ∪ rd k l
  let C := fun k l ↦ cx k l*(1+2*ca k l*cc k l*cd k l)+cc k l*cd k l
  refine ⟨rect,C,fun k l ↦ by
    have := hx k l; have := hca k l; have := hcc k l; have := hcd k l
    dsimp only [C]; positivity,?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap g
  have gapPos : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.pure_draw_transport j z hz t hε selected).1.ne) hε)
  let down := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) false
  let up := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) true
  let f := down 0 (g 1) - down 1 (g 0)
  obtain ⟨Y,hY,yCost⟩ := curl P j z hz t hε selected hm f
  change down 1 (up 0 Y) - down 0 (up 1 Y) = down 0 (g 1) - down 1 (g 0) at hY
  let h := fun i : Fin 2 ↦ g i + up i Y
  have closed : down 0 (h 1) = down 1 (h 0) := by
    dsimp only [h]; rw [map_add,map_add]
    exact (sub_eq_sub_iff_add_eq_add.mp hY).symm.trans (add_comm _ _)
  have data := field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  obtain ⟨X,hX,xCost⟩ := primitive m hm U (gram.symm ▸ data.2.2.2.2.2.2.1) h closed
  refine ⟨X,Y,fun i ↦ by rw [hX i]; exact add_sub_cancel_right _ _,?_⟩
  intro k l
  let L := ordinaryPhysicalRowPrice m U
  let G := ordinaryPrimitiveGramPrice m U
  let total := ∑ i : Fin 2, ((rect k l).sup p) (g i)
  let coeff := cc k l*gap⁻¹*(L*cd k l)
  have hL : 0 ≤ L := by dsimp only [L,ordinaryPhysicalRowPrice]; positivity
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

private theorem ordinary_collect_pair_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (X Y : SchwartzMap Model ℂ) (g : Fin 2 → SchwartzMap Model ℂ) (fee : ℝ), 0 ≤ fee →
        (∀ w j, SchwartzMap.seminorm ℂ w j X + SchwartzMap.seminorm ℂ w j Y ≤
          C w j*fee*∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i)) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) X + (out.sup (schwartzSeminormFamily ℂ Model ℂ)) Y ≤
          K*fee*∑ i : Fin 2, (r.sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out,C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r,2*K,by positivity,?_⟩
  intro X Y g fee hfee bound
  let H := ∑ i : Fin 2,(r.sup p) (g i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have terms (i : ℕ × ℕ) (hi : i ∈ out) : p i X + p i Y ≤ K*fee*H := by
    have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
    have incl : (s i.1 i.2).sup p ≤ r.sup p := Finset.sup_mono (Finset.subset_biUnion_of_mem (fun q ↦ s q.1 q.2) hi)
    exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hfee)
      (Finset.sum_le_sum fun j _ ↦ incl (g j)) (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (mul_nonneg hK hfee))
  have nonneg := mul_nonneg (mul_nonneg hK hfee) hH
  have XX := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=X) nonneg
    (fun i hi ↦ (le_add_of_nonneg_right (apply_nonneg (p i) Y)).trans (terms i hi))
  have YY := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=Y) nonneg
    (fun i hi ↦ (le_add_of_nonneg_left (apply_nonneg (p i) X)).trans (terms i hi))
  exact (add_le_add XX YY).trans_eq (by dsimp only [H]; ring)

private theorem ordinary_offset_real_complex_rectangle
    (s : Finset (ℕ × ℕ)) (f : SchwartzMap Model ℂ) :
    (s.sup (schwartzSeminormFamily ℝ Model ℂ)) f = (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
  rfl

/-- At the doubled letter the Gaussian floor and cap determine all coordinate
prices before the sheet and its mark. The equations and estimates both use
the physical offset variable of the two original columns. -/
theorem exists_physical_double_rows_rectangle (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε →
        P.PolynomialGaussianBounds P.samplingRadius floor cap →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := 2*(|spectralMinus (gramCross U) (gramDet U)| *ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ A B : SchwartzMap Model ℂ,
          (∀ i y, physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y = g i y) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            C k l*(1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let R := 2+cap+Real.sqrt (2*2*cap)+(Real.sqrt (2*2*floor))⁻¹
  have nonnegR : 0 ≤ (Real.sqrt (2*2*floor))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg (2*2*floor))
  have sqR : 0 ≤ Real.sqrt (2*2*cap) := Real.sqrt_nonneg (2*2*cap)
  have big : 2 ≤ R :=
    (le_add_of_nonneg_right upper).trans ((le_add_of_nonneg_right sqR).trans (le_add_of_nonneg_right nonnegR))
  have one : 1 ≤ R := (by norm_num : (1:ℝ) ≤ 2).trans big
  choose lf cf hf forward using (fun k l ↦ physicalSchwartzTransport_uniform_prices (X:=Model) R one k l)
  choose lb cb hb backward using (fun k l ↦ physicalSchwartzUntransport_centered_uniform_prices (X:=Model) R one k l)
  obtain ⟨sp,cp,hp,pairSolve⟩ := exists_selected_ordinary_pair_rectangle (n:=n) (M:=M) (qFrame:=qFrame) (Vg:=Vg)
  choose s₁ c₁ h₁ middle using (fun k l ↦ ordinary_collect_pair_rectangle (n:=n) sp cp hp (Finset.Iic (lf k l+k,l)))
  choose s₂ c₂ h₂ restore using (fun k l ↦ ordinary_collect_rectangle (n:=n)
    (fun a b ↦ Finset.Iic (lb a b+a,b)) cb hb (s₁ k l))
  refine ⟨s₂,fun k l ↦ cf k l*c₁ k l*c₂ k l,fun k l ↦
    mul_nonneg (mul_nonneg (hf k l) (h₁ k l)) (h₂ k l),?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε hε selected paid field point pair U gap g
  let H := field.angular.hessian point
  let S := CFC.sqrt (H.map Complex.im)
  let mark := P.sheetPolynomial j 1 point 0
  let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have eqB : mark.chirp = realH := by simp [mark,MaterialHaarRoom.sheetPolynomial,realH,H,field,point]
  have eqQ : mark.damping = imagH := by simp [mark,MaterialHaarRoom.sheetPolynomial,imagH,H,field,point]
  have data := field.angular.physical point (field.inside z hz t)
  obtain ⟨e,read,energy,columns,_⟩ := physical_packet_whitening H data.2.2.1 data.2.2.2.2.1 2 (by norm_num)
  have energy' (x : Model) : ‖e x‖^2 = (2*2)*mark.damping x x := by rw [eqQ]; exact energy x
  have material := paid z hz j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have capQ : ‖mark.damping‖ ≤ cap :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans material.2
  have capB : ‖mark.chirp‖ ≤ cap :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans material.2
  obtain ⟨he,hei⟩ := physical_whitening_norms mark.damping e 2 floor cap (by norm_num)
    lower upper energy' material.1 capQ
  have fwd : ‖e.toContinuousLinearMap‖ ≤ R :=
    he.trans ((le_add_of_nonneg_left (add_nonneg (by norm_num) upper)).trans (le_add_of_nonneg_right nonnegR))
  have bwd : ‖e.symm.toContinuousLinearMap‖ ≤ R :=
    hei.trans (le_add_of_nonneg_left (add_nonneg (add_nonneg (by norm_num) upper) sqR))
  have parameters : ‖((2:ℝ),(0:StrongDual ℝ Model),realH,(0:Model))‖ ≤ R := by
    have bound : ‖realH‖ ≤ R :=
      eqB ▸ (capB.trans ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
        ((le_add_of_nonneg_right sqR).trans (le_add_of_nonneg_right nonnegR))))
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),max_le_iff]
    exact ⟨big,⟨(by norm_num : (0:ℝ) ≤ 1).trans one,⟨bound,(by norm_num : (0:ℝ) ≤ 1).trans one⟩⟩⟩
  let tr := physicalSchwartzTransport 2 0 realH e (0:Model)
  let inv := physicalSchwartzUntransport 2 0 realH e (0:Model)
  obtain ⟨X,Y,eqn,cost⟩ := pairSolve P j z hz t hε selected (m:=2) (by norm_num) (fun i ↦ inv (g i))
  refine ⟨tr X,tr Y,?_,?_⟩
  · intro i y
    have first (f : SchwartzMap Model ℂ) :=
      physical_ordinary_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 2 e S read energy i f y
    have actual := congrArg (fun f : SchwartzMap Model ℂ ↦ tr f y) (eqn i)
    change tr (physicalSchwartzRow 2 (U.col i) false X - physicalSchwartzRow 2 (U.col i) true Y) y =
      tr (inv (g i)) y at actual
    have weighted : U = S.map Complex.ofRealHom*pair.1 := columns pair.1
    rw [weighted,map_sub,SchwartzMap.sub_apply] at actual
    change _ = physicalSchwartzTransport 2 0 realH e 0 (physicalSchwartzUntransport 2 0 realH e 0 (g i)) y at actual
    rw [physicalSchwartzTransport_untransport] at actual
    exact (by simpa only [tr,realH,(first X).1,(first Y).2,sub_neg_eq_add] using actual)
  · intro k l
    let fee := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*(1+gap⁻¹)
    have gg : 0 ≤ gap⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hε.le))
    have gp : 0 ≤ ordinaryPrimitiveGramPrice 2 U := by dsimp only [ordinaryPrimitiveGramPrice]; positivity
    have hr : 0 ≤ ordinaryPhysicalRowPrice 2 U := by dsimp only [ordinaryPhysicalRowPrice]; positivity
    have nf : 0 ≤ fee := by dsimp only [fee]; positivity
    let sr := Finset.Iic (lf k l+k,l)
    have fCost (f : SchwartzMap Model ℂ) : SchwartzMap.seminorm ℂ k l (tr f) ≤ cf k l*(sr.sup p) f := by
      have h := forward k l 2 0 realH e 0 parameters fwd bwd f
      rw [ordinary_offset_real_complex_rectangle] at h
      exact h
    have iCost (i : Fin 2) : ((s₁ k l).sup p) (inv (g i)) ≤ c₂ k l*((s₂ k l).sup p) (g i) := by
      have h := restore k l (inv (g i)) (g i) 1 (by norm_num) (fun a b ↦ by
        have o := backward a b 2 0 realH e parameters fwd bwd (g i)
        rw [ordinary_offset_real_complex_rectangle] at o
        change SchwartzMap.seminorm ℂ a b (inv (g i)) ≤ _ at o
        simpa only [mul_one] using o)
      simpa only [mul_one] using h
    have mid := middle k l X Y (fun i ↦ inv (g i)) fee nf (fun a b ↦ by
      simpa only [fee,mul_assoc] using cost a b)
    apply (add_le_add (fCost X) (fCost Y)).trans
    rw [←mul_add]
    apply (mul_le_mul_of_nonneg_left mid (hf k l)).trans
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _ ↦ iCost i)
    rw [← Finset.mul_sum] at h
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_nonneg (h₁ k l) nf)) (hf k l)).trans_eq
    dsimp only [fee]; ring


/-- Exact error in the two first-order columns and the complementary
displacement, after pulling out the selected Fourier character. -/
def MaterialHaarRoom.ordinaryDoubleKernelRemainder
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c y : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (d : ℝ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ) : ℂ :=
  let x := c+d • y
  let field := P.original j
  let pt := (c,field.offset c+P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
  let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sym := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sym.1 sym.2.1 sym.2.2 f y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
    Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
  let comp := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (u-c)))
    (χ x : ℂ)*(Complex.I*2)*(mixedStressCovector N₁.stress ξ (h y) (k-q.val) : ℂ) +
      (d : ℂ)^2*((χ x : ℂ)*(homogeneousStress N₁.stress (F₁ ∘ (chart.symm : Model → M)) e x k : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) k : ℂ))
  (χ x : ℂ)*(rem 1 A+rem (-1) B) + (d : ℂ)*(A y*cut 1+B y*cut (-1)) + comp a + Complex.I*comp b

theorem MaterialHaarRoom.ordinary_double_kernel_strain_error
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c y : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (d : ℝ) (hd : 0 < d) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c+d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let H := (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x k : ℂ)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    H - carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
      carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ := by
  intro x G field pt ξ β k carrier cov H sym affine reg
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  let f := fun (P : SchwartzMap Model ℂ) z ↦ (χ z : ℂ)*((d : ℂ)*(carrier z*P (d⁻¹ • (z-c))))
  let g := fun z ↦ (χ z : ℂ)*((d : ℂ)^2*carrier z)
  let up := fun (h : SchwartzMap Model (StrongDual ℝ Model)) z ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (z-c)))
  let col := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    (homogeneousStress N₁.stress G (fun z ↦ (g z).re • up h z) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun z ↦ (g z).im • up h z) x k : ℂ)
  let read := fun (s : ℝ) (h : SchwartzMap Model ℂ) ↦ ordinaryColumnStrain N₁.stress G (β 0) (f h) x k +
    Complex.I*(s : ℂ)*ordinaryColumnStrain N₁.stress G (β 1) (f h) x k
  have cols : H = (read 1 A+read (-1) B)+(col a+Complex.I*col b) := by
    have h := ordinaryReturnCovectors_stress_columns N₁.stress G c d β carrier A B a b χ x k reg phase.1
    dsimp only at h
    dsimp only [H,cov,read,col,up,g,f]
    rw [h]
    push_cast
    ring
  let rem := fun (s : ℝ) (h : SchwartzMap Model ℂ) ↦
    let sy := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sy.1 sy.2.1 sy.2.2 h y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
    Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
  let comp := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    (χ x : ℂ)*(Complex.I*2)*(mixedStressCovector N₁.stress ξ (h y) (k-q.val) : ℂ) +
      (d : ℂ)^2*((χ x : ℂ)*(homogeneousStress N₁.stress G (up h) x k : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) k : ℂ))
  have modes : read 1 A + read (-1) B - carrier x*(χ x : ℂ)*P.ordinaryKernelAction j c t 2 A B y q =
      carrier x*((χ x : ℂ)*(rem 1 A+rem (-1) B)+(d : ℂ)*(A y*cut 1+B y*cut (-1))) :=
    P.two_column_cut_residual std j c y hc t q d hd A B χ l φ wave center wavelength affine reg
  have lawC (h : SchwartzMap Model (StrongDual ℝ Model)) :
      col h - carrier x*(χ x : ℂ)*(Complex.I*2)*(sym (h y) q : ℂ) = carrier x*comp h :=
    ordinary_double_complement_strain N₁.stress G ξ c y d hd.ne' q.val k h χ l φ wave center wavelength affine reg
  rw [cols]
  change _ = carrier x*((χ x : ℂ)*(rem 1 A+rem (-1) B)+(d : ℂ)*(A y*cut 1+B y*cut (-1))+comp a+Complex.I*comp b)
  linear_combination modes + lawC a + Complex.I * lawC b

/-- Reprojecting the frozen test formed from the live kernel vector has an
error with two vanishing factors, the change of projection and of original row. -/
theorem ordinary_reprojected_kernel_drift
    {S Q : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B₁ B₀ : S →L[ℝ] Q) (onto₁ : Function.Surjective B₁) (onto₀ : Function.Surjective B₀) (v : S) :
    let P₁ := metricKernelProjection met B₁
    let P₀ := metricKernelProjection met B₀
    let R₀ := metricRowRightInverse met B₀
    P₁ (P₀ (P₁ v)) - P₁ v = (P₁-P₀) (R₀ ((B₁-B₀) (P₁ v))) := by
  intro P₁ P₀ R₀
  let k := P₁ v
  have member : k ∈ B₁.ker := metricKernelProjection_mem met positive B₁ onto₁ v
  have bk : B₁ k = 0 := member
  have pk : P₁ k = k := metricKernelProjection_of_mem met B₁ k member
  have right : Function.RightInverse R₀ B₀ := metricRowRightInverse_rightInverse met positive B₀ onto₀
  have kill (z : Q) : P₀ (R₀ z) = 0 := by
    change R₀ z - R₀ (B₀ (R₀ z)) = 0
    rw [right,sub_self]
  have projected : P₀ k = k-R₀ (B₀ k) := rfl
  change P₁ (P₀ k) - k = (P₁-P₀) (R₀ ((B₁-B₀) k))
  rw [projected,map_sub,pk,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,bk,zero_sub,map_neg,
    map_neg,map_neg,kill,neg_zero,sub_zero]
  abel

/-- The leading Fourier derivative of the live test error uses the purchased
material rows on the original patch. Its price retains the terminal gain Δ
and one power of the Hermite width d after differentiation by the carrier. -/
theorem exists_ordinary_reprojected_kernel_drift_price
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ v : Vg, v ≠ 0 → 0 < met v v) (Rrows R_B : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω K : Set Model) (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : Model → Target)
        (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
        (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame),
      PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b : ℝ) →
      ∀ (χ : Model → ℝ) (bχ : {s : ℝ // 0 < s}) (Cχ : ℝ),
        ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap Model ℝ) (L : StrongDual ℝ Vg) (w : ℕ),
        let B := physicalMaterialShapeRow j μ G frame strength
        let P := fun x ↦ metricKernelProjection met (B x)
        let x := fun y : Model ↦ c+d • y
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2*SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (v : Vg) (y : Model) (k : ℕ), k ≤ N →
          ‖y‖^w * ‖iteratedFDeriv ℝ k (fun z ↦
            χ (x z)*((m/d)*(p z*L (P (x z) (P c (P (x z) v))-P (x z) v)))) y‖ ≤
              ((max 1 (d/(bχ : ℝ)))^N*Cχ)*|m| *‖L‖*C*(Δ*d/(b : ℝ)^2)*‖v‖*rectangle := by
  obtain ⟨C,hC,buy⟩ := exists_physicalHermite_geometry_normal_row_variation_price_all_ranks
    (n:=n) j met positive Rrows R_B N first
  refine ⟨C,hC,?_⟩
  intro b Ω K Δ hΔ small op convex inside μ cG G₀ F₀ E₀ G frame strength geo c hc d hd fit χ bχ Cχ cut supp
  intro m p L w B P x rectangle v y k hk
  have pay := buy qFrame b Ω K Δ hΔ small op convex inside μ cG G₀ F₀ E₀ G frame strength geo
    c hc d hd fit χ bχ Cχ cut supp m p L w v y k hk
  let R₀ := metricRowRightInverse met (B c)
  have eqn : (fun z ↦ χ (x z)*((m/d)*(p z*L (P (x z) (P c (P (x z) v))-P (x z) v)))) =
      fun z ↦ χ (x z)*((m/d)*(p z*L ((P (x z)-P c) (R₀ ((B (x z)-B c) (P (x z) v)))))) := by
    funext z
    by_cases hit : x z ∈ Ω
    · rw [show P (x z) (P c (P (x z) v))-P (x z) v = _ from
        ordinary_reprojected_kernel_drift met positive (B (x z)) (B c)
          (geo.onto (x z) hit) (geo.onto c (inside hc)) v]
    · have zero : χ (x z) = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hit (inside (supp h)))
      simp only [zero,zero_mul]
  rw [eqn]
  exact pay

/-- The same two placed displacements realize the entire folded physical strain on every material test.
The remaining projection term retains both original differences and its measured cutoff. -/
theorem MaterialHaarRoom.exists_placed_quartic_double_residual
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    {floor cap : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (χ : Model → ℝ) (U V : M → Target),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → wave l = d^2 → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift := by
  intro Ω field addr ξ β sym label rows carrier G str rank metric geo
  obtain ⟨A,B,a,b,χ,U,V,hχ,cχ,kχ,buffer,sU,sV,kU,kV,solve,read⟩ :=
    P.exists_placed_quartic_double_return j c hc t pos sel lower upper paid he sF nonzero
      ka kb kc ia ib ic sa sb sc source ss cs sub l grade d hd φ wave regφ rank metric geo
  refine ⟨A,B,a,b,χ,U,V,hχ,cχ,kχ,buffer,sU,sV,kU,kV,?_⟩
  intro y u w center x hx wavelength affine v proj k q R₀ drift row cov hom strain
  have px : N₁.metric x = N₁.metric c := metric x hx
  have delta : proj x q.val-k = drift := by
    change metricKernelProjection (N₁.metric x) (N₁.row x)
      (metricKernelProjection (N₁.metric c) (N₁.row c)
        (metricKernelProjection (N₁.metric x) (N₁.row x) v)) -
      metricKernelProjection (N₁.metric x) (N₁.row x) v =
      (metricKernelProjection (N₁.metric x) (N₁.row x)-metricKernelProjection (N₁.metric c) (N₁.row c))
        (metricRowRightInverse (N₁.metric c) (N₁.row c)
          ((N₁.row x-N₁.row c) (metricKernelProjection (N₁.metric x) (N₁.row x) v)))
    rw [px]
    exact ordinary_reprojected_kernel_drift (N₁.metric c) (N₁.positive c (P.inDomain hc))
      (N₁.row x) (N₁.row c) (N₁.onto x (P.inDomain hx.1)) (N₁.onto c (P.inDomain hc)) v
  have hr : row (proj x q.val) - row k = row drift := by
    rw [←delta]; simp only [row,map_sub,Complex.ofReal_sub]; ring
  have hh : hom (proj x q.val) - hom k = hom drift := by
    rw [←delta]; simp only [hom,map_sub,Complex.ofReal_sub]; ring
  have mask : (χ x : ℂ)*row (proj x q.val) = row (proj x q.val) := by
    by_cases src : x ∈ tsupport source
    · rw [(buffer x src).eq_of_nhds]; simp
    · have zero : source x = 0 := image_eq_zero_of_notMem_tsupport src
      simp [row,rows,quarticFoldedSourceRows,zero]
  have kern := P.ordinary_double_kernel_strain_error std j c y hc t q d hd A B a b χ
    l φ wave center wavelength affine (hχ.differentiable (by simp) x)
  change hom (proj x q.val)-carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q+
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
    carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ at kern
  have solved : P.ordinaryKernelAction j c t 2 A B y q + Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) =
      row (proj x q.val)/2 := solve y q
  rw [solved] at kern
  have masked : carrier x*(χ x : ℂ)*(row (proj x q.val)/2) = carrier x*row (proj x q.val)/2 := by
    calc
      _ = carrier x*((χ x : ℂ)*row (proj x q.val))/2 := by ring
      _ = _ := by rw [mask]
  rw [masked] at kern
  have actual : (strain U : ℂ) + Complex.I*(strain V : ℂ) = carrier x*(row v-row k)+2*hom k := by
    have h := read x hx u w
    change (strain U : ℂ) + Complex.I*(strain V : ℂ) =
      carrier x*((((rows.1 x v-rows.1 x k : ℝ) : ℂ))+Complex.I*((rows.2 x v-rows.2 x k : ℝ) : ℂ))+2*hom k at h
    rw [h]
    dsimp only [row]; push_cast; ring
  rw [actual]
  linear_combination (norm := ring_nf) 2*kern + carrier x*hr - 2*hh

end PhysicalPureSymbolExpansion

#print axioms MaterialHaarRoom.projectedOrdinarySymbol_jet
#print axioms ordinaryOffsetOperator_eq
#print axioms MaterialHaarRoom.ordinaryKernelAction_first
#print axioms MaterialHaarRoom.two_column_offset_residual

section PureOrdinarySchwartzPrice

open Module Finset Metric
open scoped LineDeriv

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

private theorem ordinary_dilatedJet {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (d:ℝ) (positive:0≤d) (k:ℕ) (Y:Model):
    ‖iteratedFDeriv ℝ k (fun y↦g (c+d • y)) Y‖=
      d^k*‖iteratedFDeriv ℝ k g (c+d • Y)‖:=by
  let shifted:=fun y:Model↦g (c+y)
  have reg:ContDiff ℝ k shifted:=(regular.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have scaled:=congrFun (iteratedFDeriv_comp_const_smul d reg) Y
  change ‖iteratedFDeriv ℝ k (fun y↦shifted (d • y)) Y‖=_
  rw [scaled,norm_smul,norm_pow,Real.norm_of_nonneg positive]
  exact congrArg (fun A↦d^k*‖A‖) (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=g) k c (d • Y))

private theorem materialFirstDifference_smooth {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (reg:ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (materialFirstDifference d c g) :=
  ((reg.comp (contDiff_const.add (contDiff_id.const_smul d))).sub contDiff_const).const_smul d⁻¹

private theorem materialSecondDifference_smooth {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d:ℝ) (c:Model) (g:Model→F) (reg:ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (materialSecondDifference d c g) :=
  (((reg.comp (contDiff_const.add (contDiff_id.const_smul d))).sub contDiff_const).sub
    ((fderiv ℝ g c).contDiff.const_smul d)).const_smul ((d⁻¹)^2)

/-- Differentiating the divided remainders removes one order of Taylor
subtraction. These identities include the zero and first offset derivatives. -/
private theorem ordinary_difference_fderiv {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (d:ℝ) (hd:0<d):
    fderiv ℝ (materialFirstDifference d c g)=(fun y↦fderiv ℝ g (c+d • y)) ∧
    fderiv ℝ (materialSecondDifference d c g)=materialFirstDifference d c (fderiv ℝ g) := by
  let scale:=d • ContinuousLinearMap.id ℝ Model
  have affine (y:Model):HasFDerivAt (fun z:Model↦c+d • z) scale y:=
    scale.hasFDerivAt.const_add c
  have deriv (y:Model):HasFDerivAt (fun z↦g (c+d • z)) (d • fderiv ℝ g (c+d • y)) y:=by
    have original:=(regular.differentiable (by simp) (c+d • y)).hasFDerivAt.comp y (affine y)
    have hcomp : (fderiv ℝ g (c+d • y)).comp scale = d • fderiv ℝ g (c+d • y) := by
      ext v; simp [scale]
    rw [← hcomp]
    exact original
  constructor
  · funext y
    have he:=(((deriv y).sub_const (g c)).const_smul d⁻¹).fderiv
    change fderiv ℝ (materialFirstDifference d c g) y = _ at he
    simpa [smul_smul,hd.ne'] using he
  · funext y
    have he:=((((deriv y).sub_const (g c)).sub ((fderiv ℝ g c).hasFDerivAt.const_smul d)).const_smul
      ((d⁻¹)^2)).fderiv
    change fderiv ℝ (materialSecondDifference d c g) y = _ at he
    have scaled:(d⁻¹)^2*d=d⁻¹:=by field_simp
    rw [smul_sub,smul_smul,smul_smul,scaled] at he
    simpa only [materialFirstDifference,smul_sub] using he

private theorem ordinary_mean_lipschitz {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (atZero:g 0=0) (Y:Model) (M₀:ℝ)
    (bound:∀z∈closedBall (0:Model) ‖Y‖,‖fderiv ℝ g z‖≤M₀):
    ‖g Y‖≤M₀*‖Y‖:=by
  have ha:= (convex_closedBall (0:Model) ‖Y‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _↦regular.differentiable (by simp) x) bound
    (mem_closedBall_self (norm_nonneg Y)) (show Y∈closedBall (0:Model) ‖Y‖ by simp)
  simpa only [atZero,sub_zero] using ha

/-- A global chart coefficient and its first and second divided differences
at the physical envelope scale. The cost includes exactly the original order
of subtraction and the resulting polynomial growth in the offset. -/
theorem material_divided_difference_prices {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (b d:ℝ) (hd:0<d) (hb:d≤b)
    (J:ℕ) (K:ℝ) (nn:0≤K) :
    let price:=fun (shift:ℕ) (fee:ℝ)↦∀k≤J,∀x:Model,
      b^k*‖iteratedFDeriv ℝ (k+shift) g x‖≤fee
    (price 0 K→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (fun y↦g (c+d • y)) Y‖≤K) ∧
    (price 1 K→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (materialFirstDifference d c g) Y‖≤K*(1+‖Y‖)) ∧
    (price 2 (K/b)→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (materialSecondDifference d c g) Y‖≤
      (K/b)*(1+‖Y‖)^2) := by
  intro price
  have bp:0<b:=hd.trans_le hb
  let diff:=materialFirstDifference d c g
  let diff₂:=materialSecondDifference d c g
  have first (g':Model→F) (reg':ContDiff ℝ ∞ g'):ContDiff ℝ ∞ (materialFirstDifference d c g'):=
    materialFirstDifference_smooth d c g' reg'
  have s₂:ContDiff ℝ ∞ diff₂:=materialSecondDifference_smooth d c g regular
  have dr:=ordinary_difference_fderiv g regular c d hd
  have dgSmooth:ContDiff ℝ ∞ (fderiv ℝ g):=regular.fderiv_right (by simp)
  have ddr:=ordinary_difference_fderiv (fderiv ℝ g) dgSmooth c d hd
  have dclip (k:ℕ) (a:ℝ) (ha:0≤a):d^k*a≤b^k*a:=by gcongr
  have smoothGrad:ContDiff ℝ ∞ (materialFirstDifference d c (fderiv ℝ g)):=
    materialFirstDifference_smooth d c (fderiv ℝ g) dgSmooth
  refine ⟨?_,?_,?_⟩
  · intro pay k hk Y
    rw [ordinary_dilatedJet g regular c d hd.le]
    exact (dclip k _ (norm_nonneg _)).trans (by simpa using pay k hk (c+d • Y))
  · intro pay k hk Y
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      have grad z:‖fderiv ℝ diff z‖≤K:=by
        rw [show fderiv ℝ diff=fderiv ℝ (materialFirstDifference d c g) from rfl,dr.1]
        have h0 := pay 0 (Nat.zero_le _) (c+d • z)
        change b^0 * ‖iteratedFDeriv ℝ 1 g (c+d • z)‖ ≤ K at h0
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using h0
      have m:=ordinary_mean_lipschitz diff (first g regular) (by simp [diff,materialFirstDifference]) Y K
        (fun z _↦grad z)
      exact m.trans (by nlinarith only [nn])
    · rw [←norm_iteratedFDeriv_fderiv,dr.1,ordinary_dilatedJet (fderiv ℝ g) dgSmooth c d hd.le,
          norm_iteratedFDeriv_fderiv]
      exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) _)).trans
        (by nlinarith only [mul_nonneg nn (norm_nonneg Y)])
  · intro pay k hk Y
    let R:=K/b
    have nr:0≤R:=div_nonneg nn bp.le
    have hess z:‖fderiv ℝ (fderiv ℝ g) z‖≤R:=by
      rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      simpa only [zero_add,pow_zero,one_mul] using pay 0 (Nat.zero_le _) z
    have grad (z:Model):‖fderiv ℝ diff₂ z‖≤R*‖z‖:=by
      rw [show fderiv ℝ diff₂=fderiv ℝ (materialSecondDifference d c g) from rfl,dr.2]
      exact ordinary_mean_lipschitz _ smoothGrad (by simp [materialFirstDifference])
        z R (fun u _↦by rw [ddr.1];exact hess _)
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      have bound:=ordinary_mean_lipschitz diff₂ s₂ (by simp [diff₂,materialSecondDifference]) Y
        (R*‖Y‖) (fun z hz↦(grad z).trans (mul_le_mul_of_nonneg_left (by simpa using hz) nr))
      exact bound.trans (by nlinarith only [nr,mul_nonneg nr (norm_nonneg Y)])
    · rcases k with _|k
      · rw [norm_iteratedFDeriv_one]
        exact (grad Y).trans (by nlinarith only [nr,mul_nonneg nr (norm_nonneg Y),mul_nonneg nr (sq_nonneg ‖Y‖)])
      · rw [←norm_iteratedFDeriv_fderiv,dr.2,←norm_iteratedFDeriv_fderiv,ddr.1,
          ordinary_dilatedJet (fderiv ℝ (fderiv ℝ g)) (dgSmooth.fderiv_right (by simp)) c d hd.le,
          norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
        exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) _)).trans
          (by nlinarith only [mul_nonneg nr (norm_nonneg Y),mul_nonneg nr (sq_nonneg ‖Y‖)])


/-- The finite Schwartz rectangle used by one application of the offset
remainder. The extra two weight orders pay the quadratic Taylor growth.
The extra derivative pays the original first-order transport. -/
def ordinarySchwartzRectangle (n J:ℕ) (f:SchwartzMap (E n) ℂ):ℝ :=
  2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)) f

private theorem ordinary_rectangle_read (J:ℕ) (f:SchwartzMap Model ℂ) (Y:Model)
    {k s:ℕ} (hk:k≤J) (hs:s≤J):
    (1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ s (f:Model→ℂ) Y‖≤ordinarySchwartzRectangle n J f ∧
    ∀v:Model,‖v‖≤1→(1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ s
      (fun y↦fderiv ℝ (f:Model→ℂ) y v) Y‖≤ordinarySchwartzRectangle n J f := by
  have cost (a:ℕ) (ha:a≤J+1): (1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ a (f:Model→ℂ) Y‖≤
      ordinarySchwartzRectangle n J f :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(J+2,J+1)) (by omega) ha f Y
  refine ⟨cost s (by omega),?_⟩
  intro v hv
  have h:=norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=v) (n:=s)
    (x:=Y) ((f.smooth'.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).contDiffAt)
    (by simp : (s : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rw [norm_iteratedFDeriv_fderiv] at h
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_of_le_one_left (norm_nonneg _) hv)) (by positivity)).trans (cost (s+1) (by omega))

private theorem ordinary_product_rectangle (g h:Model→ℂ) (sg:ContDiff ℝ ∞ g) (sh:ContDiff ℝ ∞ h)
    (Y:Model) (k j:ℕ) (K F₀:ℝ) (hK:0≤K)
    (gjet:∀i≤j,‖iteratedFDeriv ℝ i g Y‖≤K*(1+‖Y‖)^2)
    (hjet:∀s≤j,(1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ s h Y‖≤F₀):
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (fun y↦g y*h y) Y‖≤(2:ℝ)^j*K*F₀ := by
  let W:=1+‖Y‖
  have pw:0≤W:=by dsimp [W];positivity
  have term (i:ℕ) (hi:i<j+1):
      W^k*((j.choose i:ℝ)*‖iteratedFDeriv ℝ i g Y‖*‖iteratedFDeriv ℝ (j-i) h Y‖)
        ≤(j.choose i:ℝ)*(K*F₀) := by
    calc
      _ ≤ W^k*((j.choose i:ℝ)*(K*W^2)*‖iteratedFDeriv ℝ (j-i) h Y‖) := by
        gcongr
        exact gjet i (by omega)
      _ = (j.choose i:ℝ)*K*(W^(k+2)*‖iteratedFDeriv ℝ (j-i) h Y‖) := by rw [pow_add];ring
      _ ≤ (j.choose i:ℝ)*K*F₀ := mul_le_mul_of_nonneg_left (hjet _ (Nat.sub_le ..)) (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (𝕜:=ℝ) sg sh Y (n:=j) (by simp))
    (pow_nonneg pw k)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑i∈Finset.range (j+1),(j.choose i:ℝ)*(K*F₀) := Finset.sum_le_sum (fun i hi↦term i (Finset.mem_range.mp hi))
    _ = ((∑i∈Finset.range (j+1),j.choose i:ℕ):ℝ)*(K*F₀) := by push_cast;rw [Finset.sum_mul]
    _ = _ := by rw [Nat.sum_range_choose];push_cast;ring

/-- All entries in the finite input price refer to the coefficient or its
indicated derivative. The constant and first derivative at the packet center
are already included in the principal and first-order rows. -/
def OrdinaryOffsetCoefficientPrice (b:ℝ) (J:ℕ) (K:ℝ)
    (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) : Prop :=
  (∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ (k+2) A x‖≤K/b) ∧
  (∀i,∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ (k+1) (dir i) x‖≤K) ∧
  (∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ k Γ x‖≤K/b)

/-- A full finite rectangle for the exact remainder, with the small factor
d/b outside its price and no derivatives of an inverse oscillator. -/
theorem ordinaryOffsetRemainder_rectangle (c:Model) (d b m:ℝ) (hd:0<d) (hb:d≤b) (h₁:b≤1)
    (J:ℕ) (K:ℝ) (hK:0≤K) (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ)
    (sa:ContDiff ℝ ∞ A) (sd:∀i,ContDiff ℝ ∞ (dir i)) (sg:ContDiff ℝ ∞ Γ)
    (price:OrdinaryOffsetCoefficientPrice b J K A dir Γ) (f:SchwartzMap Model ℂ)
    {k j:ℕ} (hk:k≤J) (hj:j≤J) (Y:Model):
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (ordinaryOffsetRemainder d m c A dir Γ f) Y‖≤
      (d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^j*K*ordinarySchwartzRectangle n J f := by
  classical
  let Index:=Unit⊕(Fin n⊕Unit)
  let g:Index→Model→ℂ:=Sum.elim
    (fun _ y↦(Complex.I*(m:ℂ))*materialSecondDifference d c A y)
    (Sum.elim (fun i↦materialFirstDifference d c (dir i)) (fun _ y↦Γ (c+d • y)))
  let h:Index→Model→ℂ:=Sum.elim (fun _↦(f:Model→ℂ))
    (Sum.elim (fun i y↦fderiv ℝ (f:Model→ℂ) y (axisₛ i)) (fun _↦(f:Model→ℂ)))
  let W:=1+‖Y‖
  let C:=(1+|m|)*(K/b)
  have bp:=hd.trans_le hb
  have nkb:0≤K/b:=div_nonneg hK bp.le
  have kbc:K/b≤C:=le_mul_of_one_le_left nkb (by linarith [abs_nonneg m])
  have kc:K≤C:=((le_div_iff₀ bp).2 (mul_le_of_le_one_right hK h₁)).trans kbc
  have wn:0≤W:=by dsimp [W];positivity
  have wone:1≤W:=by dsimp [W];linarith [norm_nonneg Y]
  have w₂:W≤W^2:=by nlinarith only [wone,sq_nonneg (W-1)]
  have product (a:Index):ContDiff ℝ ∞ (g a) ∧ ContDiff ℝ ∞ (h a) := by
    rcases a with u|i
    · exact ⟨contDiff_const.mul (materialSecondDifference_smooth d c A sa), f.smooth'⟩
    · rcases i with i|u
      · exact ⟨materialFirstDifference_smooth d c (dir i) (sd i),
          (f.smooth'.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const⟩
      · exact ⟨sg.comp (contDiff_const.add (contDiff_id.const_smul _)),f.smooth'⟩
  have gp (a:Index) (i:ℕ) (hi:i≤j):‖iteratedFDeriv ℝ i (g a) Y‖≤C*W^2 := by
    have ij:=hi.trans hj
    rcases a with u|s
    · let L:=materialSecondDifference d c A
      change ‖iteratedFDeriv ℝ i (fun y↦(Complex.I*(m:ℂ))*L y) Y‖≤_
      have ls:ContDiff ℝ ∞ L:=materialSecondDifference_smooth d c A sa
      change ‖iteratedFDeriv ℝ i (fun y↦(Complex.I*(m:ℂ)) • L y) Y‖≤_
      rw [iteratedFDeriv_const_smul_apply' (ls.contDiffAt.of_le (by simp)),norm_smul,norm_mul,
        Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have raw:‖iteratedFDeriv ℝ i L Y‖≤(K/b)*W^2:=
        (material_divided_difference_prices A sa c b d hd hb J K hK).2.2 price.1 i ij Y
      calc
        _ ≤ |m| *((K/b)*W^2):=mul_le_mul_of_nonneg_left raw (abs_nonneg _)
        _ ≤ C*W^2:=by dsimp [C];nlinarith only [mul_nonneg nkb (sq_nonneg W)]
    · rcases s with a|u
      · have first:=(material_divided_difference_prices (dir a) (sd a) c b d hd hb J K hK).2.1
          (price.2.1 a) i ij Y
        exact first.trans (mul_le_mul kc w₂ wn (nkb.trans kbc))
      · have base:=(material_divided_difference_prices Γ sg c b d hd hb J (K/b) nkb).1
          (by simpa using price.2.2) i ij Y
        exact base.trans (kbc.trans (le_mul_of_one_le_right (nkb.trans kbc) (wone.trans w₂)))
  have hp (a:Index) (s:ℕ) (hs:s≤j): W^(k+2)*‖iteratedFDeriv ℝ s (h a) Y‖≤ordinarySchwartzRectangle n J f := by
    have both:=ordinary_rectangle_read J f Y hk (hs.trans hj)
    rcases a with u|(i|u)
    · exact both.1
    · exact both.2 (axisₛ i) (by simp [EuclideanSpace.single, PiLp.norm_single])
    · exact both.1
  have terms (a:Index): W^k*‖iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y‖≤
      (2:ℝ)^j*C*ordinarySchwartzRectangle n J f :=
    ordinary_product_rectangle _ _ (product a).1 (product a).2 Y k j C _
      (nkb.trans kbc) (gp a) (hp a)
  let total:=fun y↦∑a:Index,g a y*h a y
  have regular:ContDiff ℝ ∞ total := ContDiff.sum (s:=Finset.univ) (fun i _↦(product i).1.mul (product i).2)
  have eq:ordinaryOffsetRemainder d m c A dir Γ f=fun y↦d • total y := by
    funext y
    simp [ordinaryOffsetRemainder,total,Index,Fintype.sum_sum_type,g,h,Complex.real_smul,add_assoc,mul_add]
  rw [eq,iteratedFDeriv_const_smul_apply' (regular.contDiffAt.of_le (by simp)),norm_smul,Real.norm_of_nonneg hd.le]
  have sumj:iteratedFDeriv ℝ j total Y=∑a:Index,iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y:=by
    exact iteratedFDeriv_fun_sum_apply (fun a _↦((product a).1.mul (product a).2).contDiffAt.of_le (by simp))
  rw [sumj]
  calc
    _ ≤ d*(W^k*∑a:Index,‖iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y‖) := by
      rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg wn k)) hd.le
    _ ≤ d*∑a:Index,(2:ℝ)^j*C*ordinarySchwartzRectangle n J f := by
      rw [Finset.mul_sum];exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _↦terms a)) hd.le
    _ = _ := by simp [Index,C,Fintype.card_sum] <;> ring

#print axioms material_divided_difference_prices
#print axioms ordinaryOffsetRemainder_rectangle

end PureOrdinarySchwartzPrice
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
