import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Feedback.MaterialGridEntry

/-!
# Fixed truncation of the radial material grid

The radial width gives the exponent e/640 directly. This buys the
Taylor remainder at the already reserved order even when the sampling
exponents are subsequently made smaller by the velocity bounds.
-/

noncomputable section
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

/-- All derivative slots needed by the primary comparison fit in the
same paid quartic order, including the original reader reserve. -/
theorem material_radial_order_budget (n stage m : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let N := quarticFeedbackBase m depth (0:Fin 2).castSucc
    let J := quarticFeedbackBase (m+p+3) depth (0:Fin 2).castSucc + 3
    N+p+5 ≤ J ∧ J+514 ≤ quarticFeedbackOrder m depth ∧
      (9/8:ℝ) < ((p+1:ℕ):ℝ)*(blockExponent stage/640) := by
  intro depth p N J
  have paid : 4 < ((depth+1:ℕ):ℝ)*physicalFeedbackMargin stage :=
    (nativeGridFeedbackDepth_spec n stage).1
  have small := blockExponent_le stage
  have positive := blockExponent_pos stage
  have slots : 520 ≤ depth := by
    by_contra bad
    have bound : ((depth+1:ℕ):ℝ) ≤ 520 := by
      exact_mod_cast (show depth+1 ≤ 520 by omega)
    have upper := mul_le_mul_of_nonneg_right bound positive.le
    unfold physicalFeedbackMargin at paid
    linarith only [paid,upper,small]
  have filled : p+520 = depth := Nat.sub_add_cancel slots
  have add : ((p+1:ℕ):ℝ)+520 = ((depth+1:ℕ):ℝ) := by
    exact_mod_cast (show p+1+520 = depth+1 by omega)
  rw [← add] at paid
  unfold physicalFeedbackMargin at paid
  refine ⟨?_,?_,by linarith only [paid,small]⟩
  · change m+2*(depth+1)+p+5 ≤ m+p+3+2*(depth+1)+3
    omega
  · change m+p+3+2*(depth+1)+3+514 ≤ m+5+3*depth
    omega

variable {n stage : ℕ}

/-- The two true labels share a single radial estimate. No lower bound
on the selected beta or eta is needed. -/
theorem PhysicalFeedbackParameters.radial_taylor_ratio (P : PhysicalFeedbackParameters n stage)
    {a x : ℝ} (hp : 0 < a) (small : a ≤ 1)
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β) :
    let w := 33*a^(blockExponent stage/2-blockExponent stage/640)/128
    Real.sqrt (a^x)/w ≤ 128*a^(P.β+(blockExponent stage/640-P.β)) := by
  intro w
  have lower : blockExponent stage ≤ x := by
    rcases band with eq | eq
    · exact eq.ge
    · rw [eq]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
  have bound : Real.sqrt (a^x) ≤ a^(blockExponent stage/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [lower])
  have wp : 0 < w := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)) (by norm_num)
  apply (div_le_iff₀ wp).mpr
  refine bound.trans ?_
  calc
    _ ≤ 33*a^(blockExponent stage/2) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (by norm_num)
    _ = 128*a^(P.β+(blockExponent stage/640-P.β))*w := by
      have split : a^(blockExponent stage/2) =
          a^(P.β+(blockExponent stage/640-P.β))*a^(blockExponent stage/2-blockExponent stage/640) := by
        rw [← Real.rpow_add hp]
        congr 1
        ring
      dsimp only [w]
      rw [split]
      ring

/-- The threshold is fixed from the prices alone, using the larger
radial gain for the width term and beta for the two fine errors. -/
def materialRadialGridEntry (P : PhysicalFeedbackParameters n stage)
    (mesh degree : ℕ) (grid cont angular radius ε : ℝ) : ℝ :=
  materialGridEntry P.β (blockExponent stage/640-P.β)
    (nativeGridFeedbackDepth n stage-520) mesh degree grid cont angular radius ε

theorem materialRadialGridEntry_spec (P : PhysicalFeedbackParameters n stage)
    {mesh degree : ℕ} {grid cont angular radius ε : ℝ}
    (gridNN : 0 ≤ grid) (angularNN : 0 ≤ angular) (radiusNN : 0 ≤ radius) (tol : 0 < ε)
    (meshGap : (9/8:ℝ) < (mesh:ℝ)*P.β)
    (angularGap : (9/8:ℝ) < ((degree+1:ℕ):ℝ)*P.β) :
    let p := nativeGridFeedbackDepth n stage-520
    let entry := materialRadialGridEntry P mesh degree grid cont angular radius ε
    0 < entry ∧ entry < 1 ∧ ∀ a : ℝ, 0 < a → a ≤ entry →
    ∀ x : ℝ, (x = blockExponent stage ∨ x = blockExponent stage+2*P.β) →
    let d := Real.sqrt (a^x)
    let w := 33*a^(blockExponent stage/2-blockExponent stage/640)/128
    ∀ step r : ℝ, step = d*a^P.β → 0 ≤ r → r ≤ radius*a^P.β →
    0 < step ∧ step ≤ d ∧
    ((d/w)^(p+1)+(step/d)^mesh)*grid + ε*a^(9/8:ℝ) ≤ 2*ε*a^(9/8:ℝ) ∧
    cont*(d/w)^(p+1) ≤ ε*a^(9/8:ℝ) ∧ r^(degree+1)*angular ≤ ε*a^(9/8:ℝ) := by
  intro p entry
  have gap : (9/8:ℝ) < ((p+1:ℕ):ℝ)*(P.β+(blockExponent stage/640-P.β)) := by
    rw [show P.β+(blockExponent stage/640-P.β) = blockExponent stage/640 by ring]
    exact (material_radial_order_budget n stage 0).2.2
  have quote := materialGridEntry_spec (p:=p) (η:=blockExponent stage/640-P.β)
    (cont:=cont) P.beta_pos gridNN angularNN radiusNN tol
    gap meshGap angularGap
  refine ⟨quote.1,quote.2.1,?_⟩
  intro a hp charged x band d w step r same hr upper
  have wp : 0 < w := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _)) (by norm_num)
  exact quote.2.2 a hp charged d w step r (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)) wp
    (P.radial_taylor_ratio hp (charged.trans quote.2.1.le) band) same hr upper

end CriticalEmbedding.Convergence
end
