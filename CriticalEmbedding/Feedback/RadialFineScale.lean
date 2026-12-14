import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Feedback.PrimaryHermiteBudget

/-! Adjust the input amplitude of the first-harmonic solver to its
actual fourth-window wavelength.  The angular and spectral tests use
the old numerical thresholds.  The price of the Hermite visits is
summed again at the original amplitude, including the spatial count.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation
open scoped Classical BigOperators NNReal

variable {n stage : ℕ}
local notation "Pos" => {h : ℝ // 0 < h}

/-- The exit uses the square of width h^(4097 e / 8192). In the
first-harmonic construction the fine width also pays an angular factor.
Its input exponent has to remove precisely that factor. -/
def radialFineExponent (P : PhysicalFeedbackParameters n stage) : ℝ :=
  4097/4096 - 2*P.β / blockExponent stage

theorem radial_fine_exponent (P : PhysicalFeedbackParameters n stage) :
    1 ≤ radialFineExponent P ∧ radialFineExponent P ≤ 4097/4096 ∧
      radialFineExponent P * blockExponent stage + 2*P.β =
        (4097/4096)*blockExponent stage := by
  have ep := blockExponent_pos stage
  have small : 2*P.β / blockExponent stage ≤ 1/4096 :=
    (div_le_iff₀ ep).mpr (by linarith only [P.fine_width])
  have pos : 0 < 2*P.β / blockExponent stage := div_pos (mul_pos (by norm_num) P.beta_pos) ep
  unfold radialFineExponent
  refine ⟨by linarith only [small],by linarith only [pos],?_⟩
  rw [sub_mul,div_mul_cancel₀ _ ep.ne',sub_add_cancel]

private theorem radial_fine_positive (P : PhysicalFeedbackParameters n stage) :
    0 < radialFineExponent P := zero_lt_one.trans_le (radial_fine_exponent P).1

/-- Both angular tolerances are divided by exactly the same number. -/
def radialFineParameters (P : PhysicalFeedbackParameters n stage) :
    PhysicalFeedbackParameters n stage where
  β := P.β / radialFineExponent P
  η := P.η / radialFineExponent P
  beta_pos := div_pos P.beta_pos (radial_fine_positive P)
  eta_pos := div_pos P.eta_pos (radial_fine_positive P)
  fine_width := (mul_le_mul_of_nonneg_left
    (div_le_self P.beta_pos.le (radial_fine_exponent P).1)
    (by norm_num : (0:ℝ) ≤ 2)).trans P.fine_width
  determinant_loss :=
    (add_le_add (div_le_self P.eta_pos.le (radial_fine_exponent P).1)
      (mul_le_mul_of_nonneg_left (div_le_self P.beta_pos.le (radial_fine_exponent P).1)
        (mul_nonneg (by norm_num) (Nat.cast_nonneg n)))).trans P.determinant_loss

theorem radial_fine_factors (P : PhysicalFeedbackParameters n stage) :
    let t := radialFineExponent P
    let Q := radialFineParameters P
    t*Q.β = P.β ∧ t*Q.η = P.η ∧ t*Q.detLoss = P.detLoss ∧
      t*(blockExponent stage+2*Q.β) = (4097/4096)*blockExponent stage := by
  intro t Q
  have pos : 0 < t := radial_fine_positive P
  have b : t*Q.β = P.β := mul_div_cancel₀ _ pos.ne'
  have a : t*Q.η = P.η := mul_div_cancel₀ _ pos.ne'
  refine ⟨b,a,?_,?_⟩
  · unfold PhysicalFeedbackParameters.detLoss
    rw [mul_add,a,mul_left_comm t ((2:ℝ)*(n:ℝ)),b]
  rw [mul_add,mul_left_comm t 2,b]
  exact (radial_fine_exponent P).2.2

#print axioms radialFineExponent
#print axioms radial_fine_exponent
#print axioms radialFineParameters
#print axioms radial_fine_factors

/-- Exact equalities on the selected mesh.  In particular the determinant
and the multiplicity are assessed on the original, two-band register. -/
theorem radial_fine_clock (P : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (C : ℝ) :
    let y := h^radialFineExponent P
    let Q := radialFineParameters P
    let e := blockExponent stage
    let d := Real.sqrt ((h^(4097/4096:ℝ))^e)
    0 < y ∧ y ≤ h ∧ y^Q.β = h^P.β ∧ y^Q.η = h^P.η ∧
    y^Q.detLoss = h^P.detLoss ∧ y^(-Q.η) = h^(-P.η) ∧
    y^(-(C*(Q.β+Q.η))) = h^(-(C*(P.β+P.η))) ∧
    y^(e+2*Q.β) = (h^(4097/4096:ℝ))^e ∧
    Real.sqrt (y^(e+2*Q.β))*y^Q.β = d*h^P.β ∧
    Real.sqrt (y^e)*h^P.β = d ∧
    y^(2:ℝ)*y^(e+2*Q.β) ≤ h^(13/8:ℝ) := by
  intro y Q e d
  have yt : 0 < y := Real.rpow_pos_of_pos hp _
  have yh : y ≤ h := Real.rpow_le_self_of_le_one hp.le small (radial_fine_exponent P).1
  obtain ⟨b,a,g,w⟩ := radial_fine_factors P
  have clock (r s : ℝ) (eq : radialFineExponent P*r = s) : y^r = h^s := by
    unfold y
    rw [← Real.rpow_mul hp.le,eq]
  have rb : y^Q.β = h^P.β := clock _ _ b
  have width : y^(e+2*Q.β) = (h^(4097/4096:ℝ))^e := by
    exact (clock _ _ w).trans (Real.rpow_mul hp.le _ _)
  refine ⟨yt,yh,rb,clock _ _ a,clock _ _ g,clock _ _ ?_,clock _ _ ?_,width,?_,?_,?_⟩
  · rw [mul_neg,show radialFineExponent P*Q.η = P.η from a]
  · rw [mul_neg,mul_left_comm _ C,mul_add,show radialFineExponent P*Q.β = P.β from b,
      show radialFineExponent P*Q.η = P.η from a]
  · rw [width,rb]
  · dsimp only [d]
    rw [← width,two_mul,Real.rpow_add yt,Real.rpow_add yt,Real.sqrt_mul (Real.rpow_nonneg yt.le _),
      ← sq,Real.sqrt_sq (Real.rpow_nonneg yt.le _),rb]
  · have narrow : y^(e+2*Q.β) ≤ 1 :=
      Real.rpow_le_one yt.le (yh.trans small) (add_nonneg (blockExponent_pos stage).le
        (mul_nonneg (by norm_num) Q.beta_pos.le))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg yt.le _) narrow).trans
      ((Real.rpow_le_rpow yt.le yh (by norm_num : (0:ℝ) ≤ 2)).trans
        (Real.rpow_le_rpow_of_exponent_ge hp small (by norm_num)))

#print axioms radial_fine_clock

section Budget
variable {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ d a material degree : ℕ} {power : Pos}
  {P : PhysicalFeedbackParameters n stage}

/-- The requests, the derivative order and both physical degrees are
unchanged.  Transfer the full budget, including the strict determinant
inequality and every prefix. -/
theorem RegisteredHermiteBudget.radial_fine
    (paid : RegisteredHermiteBudget ids N J ℓ P d power a material degree) :
    RegisteredHermiteBudget ids N J ℓ (radialFineParameters P) d power a material degree := by
  let t := radialFineExponent P
  let Q := radialFineParameters P
  let K := registeredPrimaryReserve ids N J ℓ
  let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
  have pos : 0 < t := radial_fine_positive P
  have b : t*Q.β = P.β := (radial_fine_factors P).1
  have m : t*Q.η = P.η := (radial_fine_factors P).2.1
  obtain ⟨orders,deg,materialOrder,rect,before,each⟩ := paid
  refine ⟨orders,deg,materialOrder,rect,?_,?_⟩
  · change (K:ℝ)*Q.β < Q.η
    apply lt_of_mul_lt_mul_left _ pos.le
    rw [mul_left_comm t (K:ℝ),b,m]
    exact before
  intro s hs
  change (K:ℝ)*Q.β + (s:ℝ)*Q.η + 4*C*(Q.β+Q.η) ≤ 1/160
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add t _ (4*C*(Q.β+Q.η)),mul_add t ((K:ℝ)*Q.β),
    mul_left_comm t (K:ℝ),mul_left_comm t (s:ℝ),mul_left_comm t (4*C),mul_add t Q.β,
    b,m]
  exact (each s hs).trans (le_mul_of_one_le_left (by norm_num) (radial_fine_exponent P).1)

/-- One inverse loss and the full inflated spatial count are both included. -/
theorem RegisteredHermiteBudget.radial_count
    (paid : RegisteredHermiteBudget ids N J ℓ P d power a material degree) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    P.η + 4*C*(P.β+P.η) ≤ 1/160 := by
  intro C
  let K := registeredPrimaryReserve ids N J ℓ
  have reserve := paid.2.2.2.2.2 1 (Nat.succ_le_succ (Nat.zero_le ℓ))
  rw [Nat.cast_one,one_mul] at reserve
  exact (add_le_add
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg K) P.beta_pos.le)) le_rfl).trans reserve

#print axioms RegisteredHermiteBudget.radial_fine
#print axioms RegisteredHermiteBudget.radial_count

end Budget

/-- Keep the old numerical moment order.  The stronger strict inequality
used in its construction absorbs the rescaling of beta.  This does not
identify two noncanonical choices of a natural number. -/
theorem radial_fine_moment (P : PhysicalFeedbackParameters n stage) (N : ℕ)
    (old : blockExponent stage/640 < (N:ℝ)*P.β) :
    7*(blockExponent stage/5120) < (N:ℝ)*(radialFineParameters P).β := by
  let t := radialFineExponent P
  have slack : t*(7*(blockExponent stage/5120)) < blockExponent stage/640 := by
    have paid := mul_le_mul_of_nonneg_right (radial_fine_exponent P).2.1
      (blockExponent_pos stage).le
    dsimp only [t]
    linarith only [paid,blockExponent_pos stage]
  apply lt_of_mul_lt_mul_left _ (radial_fine_positive P).le
  rw [mul_left_comm _ (N:ℝ), (radial_fine_factors P).1]
  exact slack.trans old

#print axioms radial_fine_moment

/-- Compare the actual visit prices one by one.  The identical inverse
loss and the smaller positive power mean that the old movement theorem
can be applied to these very fields, at h and the new solver width. -/
theorem radial_fine_visit_prices (P : PhysicalFeedbackParameters n stage)
    {L : ℕ} (fee solution : Fin L → ℝ) (nf : ∀ i, 0 ≤ fee i)
    (ns : ∀ i, 0 ≤ solution i) (initial : ℝ) (start : 0 ≤ initial)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let Q := radialFineParameters P
    let gain := 7*(blockExponent stage/5120)
    let y := h^radialFineExponent P
    let old := registeredFineValues fee h P.η gain initial
    let vals := registeredFineValues fee y Q.η gain initial
    (∀ i, i ≤ L → 0 ≤ vals i ∧ vals i ≤ old i) ∧
    ∀ (i : Fin L) (position width : ℝ), 0 ≤ position →
      position * width^2 * (solution i * y^(-Q.η) * vals i.val) ≤
        position * width^2 * (solution i * h^(-P.η) * old i.val) := by
  intro Q gain y old vals
  obtain ⟨yp,yh,_,_,_,inverse,_⟩ := radial_fine_clock P hp small 0
  have inv : y^(-Q.η) = h^(-P.η) := inverse
  have lower : y^gain ≤ h^gain :=
    Real.rpow_le_rpow yp.le yh (mul_nonneg (by norm_num)
      (div_nonneg (blockExponent_pos stage).le (by norm_num)))
  have steps (i : ℕ) (hi : i ≤ L) : 0 ≤ vals i ∧ vals i ≤ old i := by
    induction i with
    | zero => exact ⟨start,le_rfl⟩
    | succ k ih =>
      let p : Fin L := ⟨k,hi⟩
      obtain ⟨nn,bound⟩ := ih (Nat.le_of_succ_le hi)
      have e₁ : vals (k+1) = fee p*y^(-Q.η)*y^gain*vals k :=
        registered_fine_values_succ fee y Q.η gain initial p
      have e₂ : old (k+1) = fee p*h^(-P.η)*h^gain*old k :=
        registered_fine_values_succ fee h P.η gain initial p
      have base : 0 ≤ fee p*h^(-P.η) := mul_nonneg (nf p) (Real.rpow_nonneg hp.le _)
      rw [e₁,e₂,inv]
      exact ⟨mul_nonneg (mul_nonneg base (Real.rpow_nonneg yp.le _)) nn,
        mul_le_mul (mul_le_mul_of_nonneg_left lower base) bound nn
          (mul_nonneg base (Real.rpow_nonneg hp.le _))⟩
  refine ⟨steps,?_⟩
  intro i position width np
  rw [inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (steps i.val i.isLt.le).2
    (mul_nonneg (ns i) (Real.rpow_nonneg hp.le _))) (mul_nonneg np (sq_nonneg _))

#print axioms radial_fine_visit_prices

/-- The price per visit has one inverse loss.  Recompute the actual sum
before multiplying by the full inflated spatial count.  The coefficients
and the fixed transition cost are given before choosing the amplitude. -/
theorem radial_fine_movement (P : PhysicalFeedbackParameters n stage)
    {L : ℕ} (fee solution : Fin L → ℝ) (nf : ∀ i, 0 ≤ fee i)
    (ns : ∀ i, 0 ≤ solution i) (initial B C : ℝ) (start : 0 ≤ initial) (nb : 0 ≤ B)
    (paid : P.η + 4*C*(P.β+P.η) ≤ 1/160) :
    let Q := radialFineParameters P
    let gain := 7*(blockExponent stage/5120)
    let unit := registeredFineValues fee 1 Q.η gain initial
    let cap := B * (∑ i, solution i * unit i.val)
    let gate := fixedSourceThreshold cap (3/160) 1
    0 < gate ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      let y := h^radialFineExponent P
      let vals := registeredFineValues fee y Q.η gain initial
      let count := y^(-(4*C*(Q.β+Q.η)))
      B * (∑ i, solution i * y^(-Q.η) * vals i.val) * count ≤ h^(-1/40:ℝ) := by
  intro Q gain unit cap gate
  have pn : 0 ≤ cap := mul_nonneg nb
    (Finset.sum_nonneg (fun i _ => mul_nonneg (ns i)
      (registered_fine_prefix fee nf 1 Q.η gain initial start i.val i.isLt.le).1))
  have threshold := fixedSourceThreshold_spec pn (by norm_num : (0:ℝ) < 3/160) one_pos
  refine ⟨threshold.1,?_⟩
  intro h hp small enter y vals count
  obtain ⟨yp,yh,_,_,_,inverse,spatial,_⟩ := radial_fine_clock P hp small (4*C)
  have amount : h^(3/160:ℝ)*cap ≤ 1 := by
    simpa only [one_mul,pow_one] using threshold.2.2 h 1 hp enter one_pos le_rfl 1 le_rfl cap pn le_rfl
  have pooled : B * (∑ i, solution i * y^(-Q.η) * vals i.val) ≤ cap * h^(-P.η) := by
    refine (mul_le_mul_of_nonneg_left
      (registered_fine_values_sharp Q fee solution nf ns y initial yp (yh.trans small) start).2.2 nb).trans_eq ?_
    dsimp only [cap]
    rw [show y^(-Q.η) = h^(-P.η) from inverse, mul_assoc B]
  have countEq : count = h^(-(4*C*(P.β+P.η))) := spatial
  have price : -P.η + -(4*C*(P.β+P.η)) ≥ (-1/40:ℝ)+3/160 := by linarith only [paid]
  calc
    _ ≤ cap * h^(-P.η) * count :=
      mul_le_mul_of_nonneg_right pooled (Real.rpow_nonneg yp.le _)
    _ = cap * h^(-P.η + -(4*C*(P.β+P.η))) := by
      rw [countEq,mul_assoc,Real.rpow_add hp]
    _ ≤ cap * h^((-1/40:ℝ)+3/160) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small price) pn
    _ = h^(-1/40:ℝ)*(h^(3/160:ℝ)*cap) := by rw [Real.rpow_add hp]; ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) amount

#print axioms radial_fine_movement


/-- Relative to the existing radius the new coarse grid is smaller.
The old observer width fits in one new owner's ball, with the explicit
smallness threshold needed for the factor 33/128. -/
theorem radial_fine_radius (P : PhysicalFeedbackParameters n stage) :
    let e := blockExponent stage
    let gate := fixedSourceThreshold 128 (e/1024) 33
    0 < gate ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      let y := h^radialFineExponent P
      let radius := 33*y^(e/2-e/640)/128
      Real.sqrt (y^e) ≤ Real.sqrt (h^e) ∧
      Real.sqrt (h^e) ≤ radius ∧ radius ≤ 33*h^(e/2-e/640)/128 := by
  intro e gate
  have ep : 0 < e := blockExponent_pos _
  have limit := fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 128)
    (div_pos ep (by norm_num : (0:ℝ) < 1024)) (by norm_num : (0:ℝ) < 33)
  refine ⟨limit.1,?_⟩
  intro h hp small entry y radius
  have yp : 0 < y := Real.rpow_pos_of_pos hp _
  have yh : y ≤ h := Real.rpow_le_self_of_le_one hp.le small (radial_fine_exponent P).1
  refine ⟨Real.sqrt_le_sqrt (Real.rpow_le_rpow yp.le yh ep.le),?_,?_⟩
  · have buy : h^(e/1024)*128 ≤ 33 := by
      simpa only [one_mul,pow_one] using
        limit.2.2 h 1 hp entry one_pos le_rfl 1 le_rfl 128 (by norm_num) le_rfl
    have fit : radialFineExponent P*(e/2-e/640) + e/1024 ≤ e*(1/2) := by
      have bound := mul_le_mul_of_nonneg_right (radial_fine_exponent P).2.1 ep.le
      linarith only [bound,ep]
    have compare : Real.sqrt (h^e) ≤ y^(e/2-e/640)*h^(e/1024) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      dsimp only [y]
      rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_ge hp small fit
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
    calc
      _ ≤ (y^(e/2-e/640)*h^(e/1024))*128 :=
        mul_le_mul_of_nonneg_right compare (by norm_num)
      _ ≤ 33*y^(e/2-e/640) := by
        rw [mul_assoc,mul_comm (33:ℝ)]
        exact mul_le_mul_of_nonneg_left buy (Real.rpow_nonneg yp.le _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow yp.le yh (by linarith only [ep] : 0 ≤ e/2-e/640))
      (by norm_num : (0:ℝ) ≤ 33)) (by norm_num : (0:ℝ) ≤ 128)

#print axioms radial_fine_radius

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
