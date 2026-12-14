import CriticalEmbedding.Feedback.HistoryProfileOrders
import CriticalEmbedding.Feedback.BandSchedule

/-! # One order for spatial sampling, both Taylor expansions and the normal return

Use the quadrature order fixed on the original compact angular body.
A larger Taylor degree is permitted.  The backward recursion pays for
all target, response, offset and shape derivatives on every layer.
Neither the order nor the exponent uses the selected angular nodes.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage levels : ℕ}

/-- The observer asks for `J` derivatives. The input to the history
recursion also covers the original normal room at order `N+3`. -/
def historyLayerOrder (n N q J : ℕ) : ℕ :=
  max (J+q+n+1) (N+3)

theorem history_layer_orders (request : ℕ → Finset (ℕ × ℕ))
    (par : PhysicalFeedbackParameters n stage) (levels N q degree : ℕ) :
    let input := historyLayerOrder n N q
    let extra := fun J => input J + degree
    let demand := historyProfileDemand request par extra
    let grade := historyGrade levels N demand
    let moments := historyProfileMoments par
    let L := 2*nativeGridFeedbackDepth n stage+1
    grade (Fin.last levels) = N ∧
    ∀ i : Fin levels,
      let J := grade i.succ
      let base := 8*(J+1)+1
      let need := historyProfileOrder request moments base (L+1+1)
      let m := input J
      let material := grade i.castSucc
      need+1 ≤ material ∧ m+degree ≤ material ∧ material ≤ grade 0 ∧
      N+3 ≤ m ∧ J+1 ≤ m ∧
      (∀ q' ≤ q, J+q'+n+1 ≤ m) ∧
      (∀ p ≤ degree, m ≤ m+degree-p ∧
        ∀ b ≤ J, b+(degree-p+1) ≤ m+degree-p ∧
        ∀ j ≤ degree-p, b+(degree-p-j+1)+j ≤ m+degree-p) := by
  intro input extra demand grade moments L
  refine ⟨(history_grade levels N demand).1,?_⟩
  intro i J base need m material
  have paid := history_profile_schedule request par extra N levels i
  have quadrature : J+q+n+1 ≤ m := le_max_left _ _
  have normal : N+3 ≤ m := le_max_right _ _
  refine ⟨paid.2.2.1,paid.2.1,paid.2.2.2.1,normal,by omega,?_,?_⟩
  · intro q' hq
    omega
  · intro p hp
    refine ⟨by omega,?_⟩
    intro b hb
    exact ⟨by omega,fun j hj => by omega⟩

#print axioms historyLayerOrder
#print axioms history_layer_orders

/-- The same ratio controls the width expansion and every shifted
centre term. The angular radius uses the original, larger exponent.
No extra Taylor choice is made when the centre or the sheet changes. -/
theorem history_layer_powers (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {q degree : ℕ}
    (bill : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    (order : q ≤ degree) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1) (i : Fin levels) :
    let w := bandWidth par levels h i.val
    let d := bandWidth par levels h (i.val+1)
    let target := h^(blockExponent stage/640)
    d/w = h^stepExponent par levels ∧
    (d/w)^(degree+1) ≤ target ∧
    (h^par.β)^degree ≤ target ∧
    (∀ p ≤ degree, (d/w)^p * (d/w)^(degree-p+1) ≤ target ∧
      ∀ j ≤ degree-p, ∀ y : ℝ, 0 ≤ y →
        (d/w)^p * ((d/w)^j * ((d/w)*y)^(degree-p-j+1)) ≤
          target * y^(degree-p-j+1)) ∧
    target ≤ h^(3*blockExponent stage/8192) := by
  intro w d target
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have exactWidth : d = w * h^stepExponent par levels :=
    (band_step par pos hp unit i.val).2.2.2.2.2
  have width : d/w = h^stepExponent par levels := by
    rw [exactWidth,mul_div_cancel_left₀ _ wp.ne']
  have steps := step_range par pos
  have exponent : blockExponent stage/640 ≤ stepExponent par levels * (degree:ℝ) :=
    bill.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast order) steps.1.le)
  have above : (d/w)^(degree+1) ≤ target := by
    rw [width,← Real.rpow_mul_natCast hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    exact exponent.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ degree) steps.1.le)
  refine ⟨width,above,?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp unit
      (exponent.trans (mul_le_mul_of_nonneg_right steps.2 (Nat.cast_nonneg _)))
  · intro p pp
    constructor
    · rw [← pow_add,show p+(degree-p+1) = degree+1 by omega]
      exact above
    · intro j jj y hy
      rw [mul_pow,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
        show p+j+(degree-p-j+1) = degree+1 by omega]
      exact mul_le_mul_of_nonneg_right above (pow_nonneg hy _)
  · apply Real.rpow_le_rpow_of_exponent_ge hp unit
    linarith only [blockExponent_pos stage]

#print axioms history_layer_powers

end CriticalEmbedding.Feedback.PhysicalBand
