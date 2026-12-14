import CriticalEmbedding.Feedback.ActualTerminalError

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Convergence Convergence.Smoothing
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {t : ℝ // 0 < t}

/-- The two absolute powers pay the count before the target is removed.
This positive entry is defined even if the margin fails. Spending the
entry below requires a strictly positive margin. -/
def registeredTerminalEntry (J : ℕ) (T reader N loss A B α β target : ℝ) : Pos :=
  let debit := |N| *(|forcingTransitionPrice T J| *(|reader| *(|A|+|B|)))
  ⟨fixedSourceThreshold debit (min α β-loss-target) 1,by
    unfold fixedSourceThreshold debit
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)⟩

#print axioms registeredTerminalEntry

private theorem terminal_invoice {h A B α β E reader : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (nn : 0 ≤ reader)
    (source : E ≤ A*h^α + B*h^β) :
    reader*E ≤ |reader| *(|A|+|B|)*h^(min α β) := by
  have left : A*h^α ≤ |A| *h^(min α β) :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hp small (min_le_left _ _))
      (Real.rpow_nonneg hp.le _) (abs_nonneg _)
  have right : B*h^β ≤ |B| *h^(min α β) :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hp small (min_le_right _ _))
      (Real.rpow_nonneg hp.le _) (abs_nonneg _)
  rw [abs_of_nonneg nn,mul_assoc reader,add_mul]
  exact mul_le_mul_of_nonneg_left (source.trans (add_le_add left right)) nn

private theorem terminal_discount {h debit y target : ℝ} (hp : 0 < h) (dn : 0 ≤ debit)
    (margin : target < y) (entered : h ≤ fixedSourceThreshold debit (y-target) 1) :
    debit*h^y ≤ h^target := by
  have fund := fixedSourceThreshold_spec dn (sub_pos.mpr margin) one_pos
  have paid : debit*h^(y-target) ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      fund.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl debit dn le_rfl
  calc
    _ = debit*h^(y-target)*h^target := by rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) paid

/-- The transition is fixed on the atlas at order J. Both physical
bands have observation width at most the squared profile width. No
extra power of the inverse amplitude is charged for the transition. -/
theorem registered_terminal_packet_entry (J : ℕ) (T reader N loss A B α β target : ℝ)
    (tn : 0 ≤ T) (rn : 0 ≤ reader) (room : target+loss < min α β) :
    let γ := min α β
    let cap := registeredTerminalEntry J T reader N loss A B α β target
    let K := |reader| *(|A|+|B|)
    let debit := |N| *(|forcingTransitionPrice T J| *K)
    0 < γ-loss-target ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
    ∀ (δ : ℝ) (d : Pos), 0 < δ → δ ≤ (d:ℝ)^2 →
    ∀ E : ℝ, 0 ≤ E → E ≤ A*h^α+B*h^β →
    let total := reader*E
    let fee := fun k : ℕ => packetTransportPrice T k * (max 1 ((δ/(d:ℝ)^2)^k) * total)
    0 ≤ total ∧ total ≤ K*h^γ ∧
    ∀ k ≤ J, 0 ≤ fee k ∧ fee k ≤ |forcingTransitionPrice T J| *K*h^γ ∧
    ∀ count : ℕ, (count:ℝ) ≤ N*h^(-loss) →
      (count:ℝ)*fee k ≤ debit*h^(γ-loss) ∧ (count:ℝ)*fee k ≤ h^target := by
  intro γ cap K debit
  have gap : target < γ-loss := (lt_sub_iff_add_lt).mpr room
  refine ⟨sub_pos.mpr gap,?_⟩
  intro h hp small entered δ d dp width E en source total fee
  have nn : 0 ≤ total := mul_nonneg rn en
  have raw : total ≤ K*h^γ := terminal_invoice hp small rn source
  refine ⟨nn,raw,?_⟩
  intro k hk
  have nonneg (p : ℕ) : 0 ≤ packetTransportPrice T p := by unfold packetTransportPrice; positivity
  have transfer : packetTransportPrice T k ≤ |forcingTransitionPrice T J| :=
    (Finset.single_le_sum (f:=packetTransportPrice T) (fun i _ => nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_abs_self _)
  have ratio : max 1 ((δ/(d:ℝ)^2)^k) = 1 :=
    max_eq_left (pow_le_one₀ (div_nonneg dp.le (sq_nonneg _))
      ((div_le_one (pow_pos d.property 2)).mpr width))
  have eq : fee k = packetTransportPrice T k * total := by unfold fee; rw [ratio,one_mul]
  have fn : 0 ≤ fee k := by rw [eq]; exact mul_nonneg (nonneg k) nn
  have paid : fee k ≤ |forcingTransitionPrice T J| *K*h^γ := by
    rw [eq,mul_assoc]
    exact mul_le_mul transfer raw nn (abs_nonneg _)
  refine ⟨fn,paid,?_⟩
  intro count bound
  have quantity : (count:ℝ) ≤ |N| *h^(-loss) :=
    bound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _))
  have net : (count:ℝ)*fee k ≤ debit*h^(γ-loss) := by
    apply (mul_le_mul quantity paid fn (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.le _))).trans_eq
    unfold debit
    rw [sub_eq_add_neg,Real.rpow_add hp]
    ring
  have dn : 0 ≤ debit := by unfold debit K; positivity
  exact ⟨net,net.trans (terminal_discount hp dn gap entered)⟩

#print axioms registered_terminal_packet_entry

/-- Spend the quadratic entry on the actual number of active packets.
The unweighted allowance is 9/8. The square of the incoming square root
then gives exactly the 2+1/8 residual of the quartic mode bill. -/
theorem registered_terminal_quadratic_payment (J : ℕ) (T reader N loss A B α β : ℝ)
    (tn : 0 ≤ T) (rn : 0 ≤ reader) (room : 9/8+loss < min α β) :
    let cap := registeredTerminalEntry J T reader N loss A B α β (9/8)
    0 < min α β-loss-9/8 ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
    ∀ x e : ℝ, x ≤ e →
    let d := Real.sqrt (h^x)
    let δ := h^e
    ∀ E : ℝ, 0 ≤ E → E ≤ A*h^α+B*h^β →
    ∀ k ≤ J, ∀ count : ℕ, (count:ℝ) ≤ N*h^(-loss) →
      let fee := packetTransportPrice T k * (max 1 ((δ/d^2)^k) * (reader*E))
      (count:ℝ)*fee ≤ h^(9/8:ℝ) ∧
      (Real.sqrt h)^2*((count:ℝ)*fee) ≤ h^(2+1/8:ℝ) := by
  intro cap
  have paid := registered_terminal_packet_entry J T reader N loss A B α β (9/8) tn rn room
  refine ⟨paid.1,?_⟩
  intro h hp small entered x e band d δ E en source k hk count active fee
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have width : δ ≤ d^2 := by
    unfold d
    rw [Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge hp small band
  have row := paid.2 h hp small entered δ ⟨d,dp⟩ (Real.rpow_pos_of_pos hp _) width E en source
  have bound : (count:ℝ)*fee ≤ h^(9/8:ℝ) := ((row.2.2 k hk).2.2 count active).2
  refine ⟨bound,?_⟩
  rw [Real.sq_sqrt hp.le,show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add hp,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left bound hp.le

/-- An uncounted target can instead be passed to a harmonic solver
which pays the overlap itself. The two usual width conventions agree
because the observer width fits the squared physical width. -/
theorem registered_terminal_harmonic_payment (J : ℕ) (T reader A B α β target : ℝ)
    (tn : 0 ≤ T) (rn : 0 ≤ reader) (room : target < min α β) :
    let cap := registeredTerminalEntry J T reader 1 0 A B α β target
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
    ∀ (δ : ℝ) (d : Pos), 0 < δ → δ ≤ (d:ℝ)^2 →
    ∀ E : ℝ, 0 ≤ E → E ≤ A*h^α+B*h^β →
    ∀ k ≤ J, packetTransportPrice T k * ((max 1 (δ/(d:ℝ)^2))^k * (reader*E)) ≤ h^target := by
  intro cap h hp small entered δ d dp width E en source k hk
  have paid := registered_terminal_packet_entry J T reader 1 0 A B α β target tn rn
    (by rwa [add_zero])
  have row := paid.2 h hp small entered δ d dp width E en source
  have count : ((1:ℕ):ℝ) ≤ 1*h^(-(0:ℝ)) := by simp
  have fee := ((row.2.2 k hk).2.2 1 count).2
  have ratio : δ/(d:ℝ)^2 ≤ 1 := (div_le_one (pow_pos d.property 2)).mpr width
  have ratioPower : (δ/(d:ℝ)^2)^k ≤ 1 := pow_le_one₀ (div_nonneg dp.le (sq_nonneg _)) ratio
  simpa only [Nat.cast_one,one_mul,max_eq_left ratioPower,max_eq_left ratio,one_pow] using fee

#print axioms registered_terminal_quadratic_payment
#print axioms registered_terminal_harmonic_payment

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
