import CriticalEmbedding.Feedback.HistoryParameterReserve
import CriticalEmbedding.Feedback.FineValues

/-! # Terminal Hermite price from the actual installed count

In the translated coordinates each step has the same factor, even
when the profile at a later grade needs more moments. The duration of
the return chain and the fourth count charge already belong to the
installed grid. The finite product therefore uses no powers of the
spatial radius from an earlier choice of grades. -/

noncomputable section
open Function Manifold IsManifold Set Filter Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation Endpoint Correction.Phase1 Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {n r ℓ : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

private theorem history_unit_chain {L : ℕ} (vals : Fin (L+1) → ℝ) (fee : Fin L → ℝ)
    (step : ∀ i, vals i.succ = fee i * vals i.castSucc) :
    vals (Fin.last L) = (∏ i, fee i)*vals 0 := by
  induction L with
  | zero => simp [Fin.last]
  | succ L ih =>
    have tail := ih (fun i => vals i.succ) (fun i => fee i.succ) (fun i => step i.succ)
    rw [Fin.prod_univ_succ]
    apply tail.trans
    change (∏ i : Fin L, fee i.succ) * vals (0:Fin (L+1)).succ = _
    rw [step 0]
    change (∏ i : Fin L, fee i.succ) * (fee 0 * vals 0) = _
    ring

/-- The full product retains the last inverse loss, as well as all four
count factors. The strict exponent is independent of the profile orders. -/
theorem history_fine_exponent (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) {C : ℝ}
    (count : 4*C*(par.β+par.η) ≤ 1/160)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1) :
    let gain := 7*(blockExponent r/5120)
    3 < (-par.η+gain)*((ℓ+1:ℕ):ℝ) + -(4*C*(par.β+par.η)) := by
  intro gain
  let d := nativeGridFeedbackDepth n r
  have depth : 4 < ((d+1:ℕ):ℝ)*((32/10000)*blockExponent r) :=
    (nativeGridFeedbackDepth_spec n r).1
  have slope : blockExponent r/800 ≤ -par.η+gain := by
    unfold gain
    linarith only [blockExponent_pos r,angle]
  have size : ℓ+1 = 2*(d+1) := by
    change ℓ = 2*d+1 at schedule
    omega
  have total := mul_le_mul_of_nonneg_right slope
    (show (0:ℝ) ≤ ((ℓ+1:ℕ):ℝ) from Nat.cast_nonneg _)
  apply lt_of_lt_of_le _ (add_le_add total (le_refl (-(4*C*(par.β+par.η)))))
  rw [size,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [depth,count]

#print axioms history_fine_exponent

/-- This is exactly the squared entry threshold used by the registered
return. The only coefficient in it is bought before the state. -/
theorem history_fine_terminal (par : PhysicalFeedbackParameters n r)
    (angle : par.η < blockExponent r/400000) {C : ℝ}
    (count : 4*C*(par.β+par.η) ≤ 1/160)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) :
    let gain := 7*(blockExponent r/5120)
    let Q := (∏ i, fee i)*initial
    let limit := min (old:ℝ) (((err:ℝ)/(1+|Q|))^2)
    0 < limit ∧ limit ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let vals := registeredFineValues fee h par.η gain initial
    vals (ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro gain Q limit
  have unit : registeredFineValues fee 1 par.η gain initial (ℓ+1) = Q := by
    let terms := registeredFineValues fee 1 par.η gain initial
    have step (i : Fin (ℓ+1)) : terms i.succ.val = fee i * terms i.castSucc.val := by
      simpa only [Real.one_rpow,mul_one] using
        registered_fine_values_succ fee 1 par.η gain initial i
    exact history_unit_chain (fun i => terms i.val) fee step
  refine ⟨lt_min old.property (pow_pos (div_pos err.property (by positivity)) _),
    min_le_left _ _,?_⟩
  intro h hp small entered vals
  have paid : Real.sqrt h ≤ (err:ℝ)/(1+|Q|) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg err.property.le (by positivity),entered.trans (min_le_right _ _)⟩
  have cap : (1+|Q|)*Real.sqrt h ≤ (err:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+|Q|)).mp paid
  have bound : Q ≤ 1+|Q| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have exponent := history_fine_exponent par angle count schedule
  let loss := 4*C*(par.β+par.η)
  have power : h^((-par.η+gain)*((ℓ+1:ℕ):ℝ) + -loss) ≤ h^(2:ℝ)*Real.sqrt h := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact (by norm_num : (2:ℝ)+1/2 ≤ 3).trans exponent.le
  have full : vals (ℓ+1) = Q*(h^(-par.η)*h^gain)^(ℓ+1) := by
    rw [← unit]
    exact (registered_fine_prefix fee nn h par.η gain initial start _ le_rfl).2
  rw [full,← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,mul_assoc,← Real.rpow_add hp]
  exact (mul_le_mul bound power (Real.rpow_nonneg hp.le _) (by positivity)).trans
    ((mul_left_comm (1+|Q|) (h^(2:ℝ)) (Real.sqrt h)).trans_le
      (mul_le_mul_of_nonneg_left cap (Real.rpow_nonneg hp.le _)))

#print axioms history_fine_terminal

variable {κ «ι» J S F M : Type*} {q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  (stress : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- The third source already contains four copies of the very same
primary counting loss. No replacement of the spectral calibration or
of either inverse rate is involved. -/
theorem history_fourth_count (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts) :
    let par := pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m rates costs
    4*(costs.primaryCount.loss:ℝ)*(par.β+par.η) ≤ 1/160 := by
  intro par
  let prices := costs.physicalAtlasPrices A win.window win.closed win.inside r m
  let buffered := fun i => (rates i).buffered
  let count := nativeGridCountRate «ι» n
  let fees := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    stress dual basis r m buffered prices count
  let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    stress dual basis m (nativeGridFeedbackDepth n r) buffered prices count
  have third : fees 2 * (par.β+par.η) ≤ 1/160 :=
    physicalSamplingParameters_fee n r Finset.univ fees (Finset.mem_univ 2)
  have included : 4*(costs.primaryCount.loss:ℝ) ≤ fees 2 := by
    change 4*(costs.primaryCount.loss:ℝ) ≤ ((4:ℕ):ℝ)*(costs.primaryCount.loss:ℝ) +
      ((book.1 2).loss:ℝ)
    rw [Nat.cast_ofNat]
    exact le_add_of_nonneg_right (book.1 2).loss.property
  exact (mul_le_mul_of_nonneg_right included (add_nonneg par.beta_pos.le par.eta_pos.le)).trans third

#print axioms history_fourth_count

theorem history_priced_terminal (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n r+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) :
    let par := pricedGridParameters (κ:=κ) (q:=q) stress dual basis A win r m rates costs
    let gain := 7*(blockExponent r/5120)
    let Q := (∏ i, fee i)*initial
    let limit := min (old:ℝ) (((err:ℝ)/(1+|Q|))^2)
    0 < limit ∧ limit ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let vals := registeredFineValues fee h par.η gain initial
    vals (ℓ+1)*h^(-(4*(costs.primaryCount.loss:ℝ)*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro par
  have angle := (history_priced_reserve (κ:=κ) (q:=q) stress dual basis A win r m rates costs).1
  have count := history_fourth_count (κ:=κ) (q:=q) stress dual basis A win r m rates costs
  exact history_fine_terminal par angle count schedule fee nn initial start old err

#print axioms history_priced_terminal

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
