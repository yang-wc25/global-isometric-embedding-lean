import CriticalEmbedding.Convergence.PhysicalReachedRowRectangle
import CriticalEmbedding.Coefficients.PhysicalHermiteSeminorm
import CriticalEmbedding.Convergence.PhysicalReachedChirpOrder

/-! Each occurrence of x/2 ± ∂ is the true physical half-coordinate or
line derivative in the Hermite oscillator. Its input rectangle is explicit.
The unique ambient L² weight is chosen before any return grades. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter MeasureTheory Module LineDeriv MvPolynomial
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal LineDeriv
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
variable {n : ℕ}

abbrev slotRect (n k l : ℕ) := (Finset.Iic (k,l)).sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)

def registered_move (adj : Bool) (i : Fin n) (f : SchwartzMap (CriticalEmbedding.E n) ℂ) : SchwartzMap (CriticalEmbedding.E n) ℂ :=
  if adj then physicalGaussianHalfCoordinate i f - firstStep n false i f
  else physicalGaussianHalfCoordinate i f + firstStep n false i f

theorem registered_move_price (n k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ adj i (f : SchwartzMap (CriticalEmbedding.E n) ℂ),
      slotRect n k l (registered_move adj i f) ≤ C * slotRect n (k+1) (l+1) f := by
  obtain ⟨C,hC,paid⟩ := first_step_rectangle n k l
  refine ⟨‖(2:ℂ)⁻¹‖*C+C,by positivity,?_⟩
  intro adj i f
  have priced (b : Bool) :
      slotRect n k l (firstStep n b i f) ≤ C * slotRect n (k+1) (l+1) f := by
    have same : slotRect n k l (firstStep n b i f) = rowRect (n:=n) k l ℂ (firstStep n b i f) := by
      dsimp only [slotRect,rowRect]
      rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]; rfl
    exact same.trans_le (paid b i f)
  have temp : (fun z : CriticalEmbedding.E n ↦ (z i : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  have half : physicalGaussianHalfCoordinate i f = (2:ℂ)⁻¹ • firstStep n true i f := by
    ext x
    rw [physicalGaussianHalfCoordinate_apply,SchwartzMap.smul_apply]
    change _ = (2:ℂ)⁻¹ • SchwartzMap.smulLeftCLM ℂ (fun z : CriticalEmbedding.E n ↦ (z i : ℂ)) f x
    rw [SchwartzMap.smulLeftCLM_apply_apply temp,smul_eq_mul,smul_eq_mul]
    ring
  have alg : slotRect n k l (physicalGaussianHalfCoordinate i f) ≤
      ‖(2:ℂ)⁻¹‖*C*slotRect n (k+1) (l+1) f := by
    rw [half,map_smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (priced true) (norm_nonneg _)
  rw [add_mul]
  cases adj
  · exact (map_add_le_add _ _ _).trans (add_le_add alg (priced false))
  · exact (map_sub_le_add _ _ _).trans (add_le_add alg (priced false))

theorem registered_oscillator_price (n k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (CriticalEmbedding.E n) ℂ,
      slotRect n k l (physicalShiftedOscillator f) ≤ C * slotRect n (k+2) (l+2) f := by
  obtain ⟨A,hA,first⟩ := registered_move_price n k l
  obtain ⟨B,hB,second⟩ := registered_move_price n (k+1) (l+1)
  refine ⟨1 + ∑ _ : Fin n, A*B,add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg hA hB),?_⟩
  intro f
  have inc : Finset.Iic (k,l) ⊆ Finset.Iic (k+2,l+2) := by
    intro i hi
    apply Finset.mem_Iic.mpr
    exact (Finset.mem_Iic.mp hi).trans ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  have le : slotRect n k l ≤ slotRect n (k+2) (l+2) := Finset.sup_mono inc
  change slotRect n k l (f + ∑ i : Fin n, registered_move true i (registered_move false i f)) ≤ _
  rw [add_mul,one_mul,Finset.sum_mul]
  refine (map_add_le_add _ _ _).trans (add_le_add (le f) ?_)
  refine (Finset.map_sum_le_sum (slotRect n k l) _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_assoc]
  exact (first true i _).trans (mul_le_mul_of_nonneg_left (second false i f) hA)

theorem registered_oscillator_power (n r k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (CriticalEmbedding.E n) ℂ,
      slotRect n k l ((physicalShiftedOscillator^[r]) f) ≤
        C * slotRect n (k+2*r) (l+2*r) f := by
  induction r generalizing k l with
  | zero => exact ⟨1,zero_le_one,fun f ↦ by simp⟩
  | succ r ih =>
    obtain ⟨A,hA,step⟩ := registered_oscillator_price n k l
    obtain ⟨B,hB,powers⟩ := ih (k+2) (l+2)
    refine ⟨A*B,mul_nonneg hA hB,?_⟩
    intro f
    rw [Function.iterate_succ_apply',mul_assoc,show k+2*(r+1)=k+2+2*r by omega,
      show l+2*(r+1)=l+2+2*r by omega]
    exact (step _).trans (mul_le_mul_of_nonneg_left (powers f) hA)

def registeredL2Weight (n : ℕ) :=
  (SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2 (volume : Measure (CriticalEmbedding.E n))).choose

theorem registered_oscillator_L2 (n r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzMap (CriticalEmbedding.E n) ℂ,
      ‖((physicalShiftedOscillator^[r]) f).toLp 2 volume‖ ≤
        C * slotRect n (registeredL2Weight n+2*r) (2*r) f := by
  obtain ⟨A,hA,calcLp⟩ :=
    (SchwartzMap.norm_toLp_le_seminorm ℂ ℂ 2 (volume : Measure (CriticalEmbedding.E n))).choose_spec
  obtain ⟨B,hB,powers⟩ := registered_oscillator_power n r (registeredL2Weight n) 0
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro f
  rw [mul_assoc]
  simpa only [zero_add] using (calcLp ((physicalShiftedOscillator^[r]) f)).trans
    (mul_le_mul_of_nonneg_left (powers f) hA)

theorem registered_offset_occupation_price (Q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ B : HilbertBasis (Fin n → ℕ) ℂ (MeasureTheory.Lp ℂ 2 (volume : Measure (CriticalEmbedding.E n))),
      let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
      (∀ α, (B α : (CriticalEmbedding.E n) → ℂ) =ᵐ[volume] fun x ↦ ((Z⁻¹ : ℝ) : ℂ) *
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (tensorHermiteMode α) * (Real.exp (-‖x‖^2/4) : ℂ)) →
      ∀ f : SchwartzMap (CriticalEmbedding.E n) ℂ,
        ∑' α : Fin n → ℕ, ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤
          C*slotRect n (registeredL2Weight n + 2*(Q+2*n)) (2*(Q+2*n)) f := by
  classical
  let T := fun f : SchwartzMap (CriticalEmbedding.E n) ℂ ↦ ((physicalShiftedOscillator^[Q+2*n]) f).toLp 2 volume
  obtain ⟨C,hC,paid⟩ := registered_oscillator_L2 n (Q+2*n)
  let weights := fun a : Fin n → ℕ ↦ (physicalOccupationHeight a^(2*n))⁻¹
  have nonneg (a : Fin n → ℕ) : 0 ≤ weights a := by
    exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  have sumWeights := occupation_summable_inverse_height (n:=n)
  refine ⟨(C : ℝ)*(∑' a,weights a),mul_nonneg hC (tsum_nonneg nonneg),?_⟩
  intro B Z original f
  have read (α : Fin n → ℕ) (u : SchwartzMap (CriticalEmbedding.E n) ℂ) :
      B.repr (u.toLp 2 volume) α = ((Z⁻¹ : ℝ) : ℂ) *
        physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) u := by
    rw [B.repr_apply_apply,MeasureTheory.L2.inner_def,physicalIntegralPair_apply,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α,u.coeFn_toLp 2 volume] with x hx hu
    rw [hx,hu]
    simp only [physicalGaussianMode_apply,physicalPolynomialValue,RCLike.inner_apply,map_mul,
      Complex.conj_ofReal,physical_hermite_eval_conj]
    ring
  have step (α : Fin n → ℕ) (u : SchwartzMap (CriticalEmbedding.E n) ℂ) :
      B.repr ((physicalShiftedOscillator u).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ) * B.repr (u.toLp 2 volume) α := by
    rw [read,read,physicalIntegralPair_number]
    ring
  have powers (J : ℕ) (α : Fin n → ℕ) :
      B.repr (((physicalShiftedOscillator^[J]) f).toLp 2 volume) α =
        ((1+∑ i,α i : ℕ) : ℂ)^J * B.repr (f.toLp 2 volume) α := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Function.iterate_succ_apply',step,ih,pow_succ]
      ring
  have major (α : Fin n → ℕ) :
      ‖B.repr (f.toLp 2 volume) α‖*physicalOccupationHeight α^Q ≤ ‖T f‖*weights α := by
    have height := zero_lt_one.trans_le (physicalOccupationHeight_one α)
    have coeff : ‖B.repr (T f) α‖ ≤ ‖T f‖ := by
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (B.repr (T f)) α
    change ‖B.repr (((physicalShiftedOscillator^[Q+2*n]) f).toLp 2 volume) α‖ ≤ ‖T f‖ at coeff
    rw [powers,norm_mul,norm_pow] at coeff
    have base : ‖((1+∑ i,α i : ℕ) : ℂ)‖ = physicalOccupationHeight α := by
      rw [Complex.norm_natCast]; rfl
    rw [base,pow_add] at coeff
    change _ ≤ ‖T f‖ * (physicalOccupationHeight α ^ (2*n))⁻¹
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos height _)]
    linarith only [coeff]
  have series := (sumWeights.mul_left ‖T f‖).of_nonneg_of_le
    (fun α ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one α)) _)) major
  have fee : ‖T f‖ ≤ (C : ℝ)*slotRect n (registeredL2Weight n + 2*(Q+2*n)) (2*(Q+2*n)) f := paid f
  calc
    _ ≤ ∑' α, ‖T f‖*weights α := series.tsum_le_tsum major (sumWeights.mul_left _)
    _ = ‖T f‖ * ∑' α,weights α := tsum_mul_left
    _ ≤ _ := (mul_le_mul_of_nonneg_right fee (tsum_nonneg nonneg)).trans_eq (by ring)

#print axioms registered_move_price
#print axioms registered_oscillator_power
#print axioms registered_offset_occupation_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
