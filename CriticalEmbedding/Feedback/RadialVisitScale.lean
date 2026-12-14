import CriticalEmbedding.Feedback.RadialFineScale

/-! Change the input of the first-harmonic solver, keeping the original
calibrated parameter and every purchased derivative order.  Charge the
actual changed inverse and spatial multiplicity on the incoming clock. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Installation
open scoped Classical BigOperators NNReal

variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

/-- This exponent moves the *input* of the solver while keeping its
actual calibrated parameter, hence its previously purchased moments,
rectangles, derivative orders and angular degree. -/
def radialVisitExponent (P : PhysicalFeedbackParameters n stage) : ℝ :=
  (4097/4096 * blockExponent stage) / (blockExponent stage + 2*P.β)

theorem radial_visit_exponent (P : PhysicalFeedbackParameters n stage) :
    let t := radialVisitExponent P
    1 ≤ t ∧ t ≤ radialFineExponent P ∧ t ≤ 4097/4096 ∧
      t*(blockExponent stage+2*P.β) = 4097/4096 * blockExponent stage := by
  intro t
  obtain ⟨lo,hi,eq⟩ := radial_fine_exponent P
  have ep := blockExponent_pos stage
  have bp := P.beta_pos
  have den : 0 < blockExponent stage + 2*P.β := add_pos ep (mul_pos (by norm_num) bp)
  have lower : 1 ≤ t := by
    apply (le_div_iff₀ den).mpr
    linarith only [eq,le_mul_of_one_le_left ep.le lo]
  have upper : t ≤ radialFineExponent P := by
    apply (div_le_iff₀ den).mpr
    rw [mul_add]
    exact eq.symm.le.trans (add_le_add le_rfl
      (le_mul_of_one_le_left (mul_nonneg (by norm_num) bp.le) lo))
  exact ⟨lower,upper,upper.trans hi,div_mul_cancel₀ _ den.ne'⟩

/-- The solver sees a smaller input but has the prescribed fourth width.
The old determinant and spectral tests imply the tests on the new input. -/
theorem radial_visit_clock (P : PhysicalFeedbackParameters n stage) {h : ℝ}
    (positive : 0 < h) (small : h ≤ 1) :
    let z := h^radialVisitExponent P
    0 < z ∧ z ≤ h ∧ z^P.β ≤ h^P.β ∧ z^P.η ≤ h^P.η ∧ z^P.detLoss ≤ h^P.detLoss ∧
    z^(blockExponent stage+2*P.β) = (h^(4097/4096:ℝ))^blockExponent stage ∧
    Real.sqrt (z^blockExponent stage)*z^P.β =
      Real.sqrt ((h^(4097/4096:ℝ))^blockExponent stage) ∧
    z^(2:ℝ)*z^(blockExponent stage+2*P.β) ≤ h^(13/8:ℝ) := by
  intro z
  have zp : 0 < z := Real.rpow_pos_of_pos positive _
  have zh : z ≤ h := Real.rpow_le_self_of_le_one positive.le small (radial_visit_exponent P).1
  have nn : 0 ≤ P.detLoss := add_nonneg P.eta_pos.le
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) P.beta_pos.le)
  have width : z^(blockExponent stage+2*P.β) = (h^(4097/4096:ℝ))^blockExponent stage := by
    dsimp only [z]
    rw [← Real.rpow_mul positive.le,← Real.rpow_mul positive.le,(radial_visit_exponent P).2.2.2]
  refine ⟨zp,zh,Real.rpow_le_rpow zp.le zh P.beta_pos.le,
    Real.rpow_le_rpow zp.le zh P.eta_pos.le,Real.rpow_le_rpow zp.le zh nn,width,?_,?_⟩
  · rw [← width,two_mul,Real.rpow_add zp,Real.rpow_add zp,Real.sqrt_mul (Real.rpow_nonneg zp.le _),
      ← sq,Real.sqrt_sq (Real.rpow_nonneg zp.le _)]
  · have narrow : z^(blockExponent stage+2*P.β) ≤ 1 :=
      Real.rpow_le_one zp.le (zh.trans small) (add_nonneg (blockExponent_pos stage).le
        (mul_nonneg (by norm_num) P.beta_pos.le))
    exact (mul_le_of_le_one_right (Real.rpow_nonneg zp.le _) narrow).trans
      ((Real.rpow_le_rpow zp.le zh (by norm_num : (0:ℝ) ≤ 2)).trans
        (Real.rpow_le_rpow_of_exponent_ge positive small (by norm_num)))

/-- The same entered threshold pays the larger radius too. -/
theorem radial_visit_radius (P : PhysicalFeedbackParameters n stage) :
    let e := blockExponent stage
    let gate := fixedSourceThreshold 128 (e/1024) 33
    0 < gate ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ gate →
      let z := h^radialVisitExponent P
      let radius := 33*z^(e/2-e/640)/128
      Real.sqrt (z^e) ≤ Real.sqrt (h^e) ∧
      Real.sqrt (h^e) ≤ radius ∧ radius ≤ 33*h^(e/2-e/640)/128 ∧ radius ≤ 1 := by
  intro e gate
  refine ⟨(radial_fine_radius P).1,?_⟩
  intro h hp small enter z radius
  have ep : 0 < e := blockExponent_pos stage
  have gap : 0 ≤ e/2-e/640 := by linarith only [ep]
  obtain ⟨pos,le,_⟩ := radial_visit_clock P hp small
  have mono {x y : ℝ} (px : 0 < x) (xy : x ≤ y) :
      33*x^(e/2-e/640)/128 ≤ 33*y^(e/2-e/640)/128 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow px.le xy gap) (by norm_num : (0:ℝ) ≤ 33)) (by norm_num)
  have middle : h^radialFineExponent P ≤ z :=
    Real.rpow_le_rpow_of_exponent_ge hp small (radial_visit_exponent P).2.1
  refine ⟨Real.sqrt_le_sqrt (Real.rpow_le_rpow pos.le le ep.le),
    ((radial_fine_radius P).2 h hp small enter).2.1.trans
      (mono (Real.rpow_pos_of_pos hp _) middle),mono pos le,?_⟩
  have pow : z^(e/2-e/640) ≤ 1 := Real.rpow_le_one pos.le (le.trans small) gap
  dsimp only [radius]
  linarith only [pow]

#print axioms radialVisitExponent
#print axioms radial_visit_exponent
#print axioms radial_visit_clock
#print axioms radial_visit_radius

section Visits

variable {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ d a material degree : ℕ} {power : Pos}
  {P : PhysicalFeedbackParameters n stage}

/-- The gate is uniform over every change of input h ↦ h^t with
1 ≤ t ≤ 2.  The original angular and spatial count is evaluated at the
actual input.  The resulting allowance is at the incoming amplitude h. -/
theorem RegisteredHermiteBudget.radial_visit_gate
    (paid : RegisteredHermiteBudget ids 7 J ℓ P d power a material degree)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial : ℝ) (start : 0 ≤ initial) (position : ℝ) (np : 0 ≤ position)
    (transport : ℝ) (nt : 0 ≤ transport) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent stage/5120)
    ∃ gate : Pos, ∀ h t : ℝ, 0 < h → h ≤ 1 → h ≤ gate → 1 ≤ t → t ≤ 2 →
      let y := h^t
      let vals := registeredFineValues fee y P.η gain initial
      let speed := position * ∑ i, solution i * y^(-P.η) * vals i.val
      transport*speed*y^(-(4*C*(P.β+P.η))) ≤ h^(-(1:ℝ)/40) := by
  intro C gain
  let unit := registeredFineValues fee 1 P.η gain initial
  let base := ∑ i, solution i * unit i.val
  let K := transport*(position*base)
  have gap : (0:ℝ) < 1/80 := by norm_num
  have cut := fixedSourceThreshold_spec (abs_nonneg K) gap one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro h t hp small enter lo hi y vals speed
  have yp : 0 < y := Real.rpow_pos_of_pos hp t
  have one : y ≤ 1 := Real.rpow_le_one hp.le small (zero_le_one.trans lo)
  have save : (abs K)*h^((1:ℝ)/80) ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 h 1 hp enter one_pos le_rfl 1 le_rfl (abs K) (abs_nonneg _) le_rfl
  have loss : y^(-(1:ℝ)/160) ≤ h^(-(1:ℝ)/80) := by
    dsimp only [y]
    rw [← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [hi])
  have pooled : (∑ i, solution i * y^(-P.η) * vals i.val) ≤ base * y^(-P.η) :=
    (registered_fine_values_sharp P fee solution nf ns y initial yp one start).2.2
  have bn : 0 ≤ base :=
    (registered_fine_values_sharp P fee solution nf ns y initial yp one start).2.1
  have amount : 0 ≤ K := mul_nonneg nt (mul_nonneg np bn)
  have count : P.η + 4*C*(P.β+P.η) ≤ 1/160 := paid.radial_count
  calc
    _ ≤ K*y^(-P.η) * y^(-(4*C*(P.β+P.η))) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg yp.le _)
      dsimp only [K,speed]
      rw [mul_assoc transport,mul_assoc position]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pooled np) nt
    _ = K*y^(-P.η + -(4*C*(P.β+P.η))) := by rw [mul_assoc,Real.rpow_add yp]
    _ ≤ K*y^(-(1:ℝ)/160) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge yp one (by linarith only [count])) amount
    _ ≤ (abs K)*h^(-(1:ℝ)/80) := mul_le_mul (le_abs_self _) loss
      (Real.rpow_nonneg yp.le _) (abs_nonneg _)
    _ = (abs K)*h^((1:ℝ)/80)*h^(-(1:ℝ)/40) := by
      rw [mul_assoc (abs K) _ (h^(-(1:ℝ)/40)),← Real.rpow_add hp,
        show (1:ℝ)/80 + -(1:ℝ)/40 = -(1:ℝ)/80 by norm_num]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) save

#print axioms RegisteredHermiteBudget.radial_visit_gate

end Visits

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
