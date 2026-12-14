import CriticalEmbedding.Feedback.HistoryReturnDiscount
import CriticalEmbedding.Feedback.HistoryFineReturnHome

/-! # Pay the two observer transports of a single positive harmonic

A fixed coefficient buys the cubic native price of both fields as
well as the transport of the residual at every requested order.
The actual harmonic width enters only after fixing this coefficient.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {s : ℝ // 0 < s}

def historyReturnTariff (T : ℝ) (m : ℕ) (unit remainder : ℝ≥0) : ℝ≥0 :=
  (max (8*packetTransitionPrice T (m+2)*(unit:ℝ))
    (forcingTransitionPrice T m*2^m*(remainder:ℝ))).toNNReal

theorem history_return_tariff
    (T : ℝ) (m : ℕ) (unit remainder : ℝ≥0)
    (source : ForcingSeedRate) (i : Fin 3) (extra : ℝ≥0)
    (h δ τ : ℝ) (hp : 0 < h) (dp : 0 < δ) (tn : 0 ≤ T)
    (v : Pos) (span : δ ≤ 2*(v:ℝ)^2)
    (native residual : ℝ) (nn : 0 ≤ native) (rn : 0 ≤ residual)
    (fields : (v:ℝ)^3*native ≤ source.value h δ τ i.val * h^(-(extra:ℝ)*τ) * (unit:ℝ))
    (jets : residual ≤ (remainder:ℝ)*h^(historyReturnDecay i)) :
    let price := historyReturnTariff T m unit remainder
    packetTransitionPrice T (m+2)*native ≤ (source.times ⟨price,extra⟩).value h δ τ i.succ.val ∧
    ∀ k ≤ m, packetTransportPrice T k * ((max 1 (δ/(v:ℝ)^2))^k*residual) ≤
      (price:ℝ)*h^(historyReturnDecay i) := by
  intro price
  let K := packetTransitionPrice T (m+2)
  have upper : max (8*K*(unit:ℝ)) (forcingTransitionPrice T m*2^m*(remainder:ℝ)) ≤
      (price:ℝ) := Real.le_coe_toNNReal _
  have kn : 0 ≤ K := by
    unfold K packetTransitionPrice
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
  constructor
  · let seed := source.value h δ τ i.val
    let factor := seed*h^(-(extra:ℝ)*τ)
    have amount : source.Pays h δ τ i.val seed :=
      ⟨source.value_nonneg hp.le dp.le _ _,le_rfl⟩
    have fnn : 0 ≤ factor := mul_nonneg amount.nonneg (Real.rpow_nonneg hp.le _)
    have root : Real.sqrt δ ≤ 2*(v:ℝ) := by
      nlinarith [Real.sq_sqrt dp.le,v.property]
    have cube : (Real.sqrt δ)^3 ≤ 8*(v:ℝ)^3 :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) root 3).trans_eq (by ring)
    have priced : (Real.sqrt δ)^3*(K*native) ≤ factor*(price:ℝ) := by
      calc
        _ ≤ 8*(v:ℝ)^3*(K*native) := mul_le_mul_of_nonneg_right cube (mul_nonneg kn nn)
        _ = 8*K*((v:ℝ)^3*native) := by ring
        _ ≤ 8*K*(factor*(unit:ℝ)) :=
          mul_le_mul_of_nonneg_left fields (mul_nonneg (by norm_num) kn)
        _ = factor*(8*K*(unit:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans upper) fnn
    have consumed : (source.times ⟨price,extra⟩).Pays h δ τ (i.val+1) (K*native) := by
      apply amount.mul_slot hp dp (mul_nonneg kn nn)
      calc
        _ ≤ factor*(price:ℝ)*((Real.sqrt δ)^3)⁻¹ := by
          rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr dp) 3),mul_comm]
          exact priced
        _ = seed*ForcingSeedRate.value ⟨price,extra⟩ h δ τ 1 := by
          unfold factor
          rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast dp.le,← Real.rpow_neg dp.le]
          simp only [ForcingSeedRate.value,Nat.cast_one,mul_one]
          norm_num <;> ring
    exact consumed.bound
  · intro k hk
    have nonneg (q : ℕ) : 0 ≤ packetTransportPrice T q := by
      unfold packetTransportPrice
      positivity
    have trans : packetTransportPrice T k ≤ forcingTransitionPrice T m :=
      Finset.single_le_sum (f:=packetTransportPrice T) (fun q _ => nonneg q)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have vp := v.property
    have up : max 1 (δ/(v:ℝ)^2) ≤ 2 :=
      max_le (by norm_num) ((div_le_iff₀ (pow_pos vp 2)).mpr span)
    have ratio := (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) up k).trans
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk)
    calc
      _ ≤ forcingTransitionPrice T m * ((2:ℝ)^m*((remainder:ℝ)*h^(historyReturnDecay i))) :=
        mul_le_mul trans (mul_le_mul ratio jets rn (by positivity))
          (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) rn)
          ((nonneg k).trans trans)
      _ = (forcingTransitionPrice T m*2^m*(remainder:ℝ))*h^(historyReturnDecay i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans upper)
        (Real.rpow_nonneg hp.le _)

#print axioms historyReturnTariff
#print axioms history_return_tariff

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
