import CriticalEmbedding.Feedback.ActualTerminalTable
import CriticalEmbedding.Feedback.ActualTerminalLatePower

/-!
# Delayed arrivals on the original finite timetable

Prices are fixed before selecting sources. Each arrival pays exactly its
remaining edges; the two last inputs retain their distinct initial powers.
The last rectangle is read directly, without an extra order-J solve.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Convergence
open scoped Classical BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n stage r : ℕ}
local notation "Pos" => {t : ℝ // 0 < t}

/-- The last incoming source shares the final occupied window. -/
def nativeOwnerWindow {r : ℕ} (i : Fin (r+1+1)) : Fin (r+1) :=
  ⟨min i.val r,Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The original time of a post-arrival edge. -/
def nativeDelayedEdge (i : Fin (r+1)) (k : Fin (r-i.val)) : Fin r :=
  ⟨i.val+k.val,by omega⟩

/-- An incoming source has one more inverse loss than previous gains. -/
def nativeDelayedArrivalPower (η gain : ℝ) (j : ℕ) : ℝ :=
  (j:ℝ)*gain-((j+1:ℕ):ℝ)*η

/-- Every actual arrival, including both final inputs, leaves the same
absolute spare exponent after its remaining edges and the original loss. -/
theorem RegisteredHermiteBudget.native_delayed_arrival_gap
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J dim target material degree : ℕ}
    {power : Pos} {par : PhysicalFeedbackParameters n stage}
    (paid : RegisteredHermiteBudget ids 7 J (r+1) par dim power target material degree)
    (schedule : r = 2*nativeGridFeedbackDepth n stage) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => power)) : ℝ)
    let K := registeredPrimaryReserve ids 7 J (r+1)
    let loss := (K:ℝ)*par.β+4*C*(par.β+par.η)
    let gain := 7*(blockExponent stage/5120)
    0 < r ∧ ∀ i : Fin (r+1), ∀ j : ℕ, i.val ≤ j →
      (n:ℝ)*par.β+17/5 ≤
        (n:ℝ)*par.β+nativeDelayedArrivalPower par.η gain j-par.η+
          (-par.η+gain)*((r-i.val:ℕ):ℝ)-loss := by
  intro C K loss gain
  have span : 2500 < ((r+1+1:ℕ):ℝ)*blockExponent stage := by
    have depth := (nativeGridFeedbackDepth_spec n stage).1
    unfold physicalFeedbackMargin at depth
    rw [schedule]
    push_cast at depth ⊢
    linarith only [depth]
  have many : (17:ℝ)/5+1/160 ≤ (r:ℝ)*gain := by
    dsimp only [gain]
    push_cast at span
    linarith only [span,blockExponent_le stage]
  have total : (K:ℝ)*par.β+((r+1+1:ℕ):ℝ)*par.η+4*C*(par.β+par.η) ≤ 1/160 :=
    paid.2.2.2.2.2 (r+1+1) le_rfl
  have net : 0 ≤ gain-par.η := by
    have bound : par.η ≤ physicalFeedbackMargin stage/4 :=
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
          par.determinant_loss
    unfold physicalFeedbackMargin at bound
    unfold gain
    linarith only [bound,blockExponent_pos stage]
  constructor
  · by_contra bad
    have zero : r = 0 := by omega
    rw [zero,Nat.cast_zero,zero_mul] at many
    norm_num at many
  intro i j after
  have spare := mul_le_mul_of_nonneg_right (show (i.val:ℝ) ≤ j by exact_mod_cast after) net
  rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
  unfold nativeDelayedArrivalPower loss
  push_cast at total ⊢
  dsimp only [gain] at many spare ⊢
  linarith only [many,spare,total]

/-- This cut depends only on the already fixed tariff and allowance. -/
def nativeDelayedCut (old err : Pos) (bill : ℝ) : Pos :=
  ⟨min (old:ℝ) (((err:ℝ)/(1+|bill|))^2),
    lt_min old.property (pow_pos (div_pos err.property (by positivity)) _)⟩

theorem native_delayed_cut_le (old err : Pos) (bill : ℝ) :
    (nativeDelayedCut old err bill : ℝ) ≤ old := min_le_left _ _

theorem native_delayed_absorb (old err : Pos) {bill h loss : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (room : loss ≤ 1/2)
    (entered : h ≤ (nativeDelayedCut old err bill:ℝ)) :
    bill*h^(-loss)*h^(3:ℝ) ≤ h^(2:ℝ)*(err:ℝ) := by
  have e : Real.sqrt h ≤ (err:ℝ)/(1+|bill|) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg err.property.le (by positivity),
      entered.trans (min_le_right _ _)⟩
  have pay : (1+|bill|)*Real.sqrt h ≤ (err:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+|bill|)).mp e
  have bound : bill ≤ 1+|bill| :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have high : h^(-loss+3) ≤ h^(2:ℝ)*Real.sqrt h := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [room])
  rw [mul_assoc,← Real.rpow_add hp]
  apply (mul_le_mul bound high (Real.rpow_nonneg hp.le _) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg hp.le _)

private theorem delayed_price_chain {L : ℕ}
    (vals : Fin (L+1) → ℝ) (b : Fin L → ℝ) (nn : ∀ i, 0 ≤ b i)
    (step : ∀ i : Fin L, vals i.succ ≤ b i*vals i.castSucc) :
    vals (Fin.last L) ≤ (∏ i, b i)*vals 0 := by
  induction L with
  | zero => simp [Fin.last]
  | succ L ih =>
    have tail := ih (fun i => vals i.succ) (fun i => b i.succ)
      (fun i => nn i.succ) (fun i => step i.succ)
    rw [Fin.prod_univ_succ]
    apply tail.trans
    have nt : 0 ≤ ∏ i : Fin L, b i.succ := Finset.prod_nonneg fun i _ => nn i.succ
    exact (mul_le_mul_of_nonneg_left (step 0) nt).trans_eq (by
      change (∏ i : Fin L, b i.succ)*(b 0*vals 0) = _
      ring)

private theorem delayed_scalar {h η gain loss β x : ℝ} {L : ℕ}
    (hp : 0 < h) (small : h ≤ 1) (power : β+17/5 ≤ x+(-η+gain)*(L:ℝ)-loss)
    (k : ℕ) (T : ℝ) :
    (4^k*(T*h^x))*((h^(-η)*h^gain)^L*h^(-loss)) ≤ |4^k*T| * h^(β+17/5) := by
  have tail : (h^(-η)*h^gain)^L*h^(-loss) = h^((-η+gain)*(L:ℝ)+(-loss)) := by
    rw [← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  calc
    _ = (4^k*T)*h^(x+(-η+gain)*(L:ℝ)-loss) := by
      rw [tail,show x+(-η+gain)*(L:ℝ)-loss = x+((-η+gain)*(L:ℝ)+(-loss)) by ring,
        Real.rpow_add hp x]
      ring
    _ ≤ _ := mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hp small power)
      (Real.rpow_nonneg hp.le _) (abs_nonneg _)

/-- Both final arrivals keep their own initial exponent. The finite
product contains only subsequent edges. No source is used to choose the cut. -/
theorem native_delayed_terminal_tariff
    (β η gain loss : ℝ) (p m : Fin (r+1+1) → ℕ)
    (fee : Fin r → ℝ) (nn : ∀ i, 0 ≤ fee i) (price : ℕ → ℝ)
    (gap : ∀ i : Fin (r+1), ∀ j : ℕ, i.val ≤ j →
      β+17/5 ≤ β+nativeDelayedArrivalPower η gain j-η+
        (-η+gain)*((r-i.val:ℕ):ℝ)-loss)
    (old err : Pos) :
    let base := fun j => |(4:ℝ)^(p j)*price (m j)|
    let fixed := fun i : Fin (r+1) => base i.castSucc+
      (if i = Fin.last r then base (Fin.last (r+1)) else 0)
    let cost := fun (i : Fin (r+1)) k => fee (nativeDelayedEdge i k)
    let bill := ∑ i, (∏ k, cost i k)*fixed i
    let limit := nativeDelayedCut old err bill
    (limit:ℝ) ≤ old ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    let charge := fun j => 4^(p j)*(price (m j)*h^(β+nativeDelayedArrivalPower η gain j.val-η))
    let amount := fun i : Fin (r+1) => charge i.castSucc+
      (if i = Fin.last r then charge (Fin.last (r+1)) else 0)
    let vals := fun i => registeredFineValues (cost i) h η gain (amount i)
    (∑ i, vals i (r-i.val))*h^(-loss) ≤ h^(β+2)*(err:ℝ) := by
  intro base fixed cost bill limit
  refine ⟨native_delayed_cut_le old err bill,?_⟩
  intro h hp small entered charge amount vals
  let mult := h^(-η)*h^gain
  let endPower := h^(β+17/5)
  have each (i : Fin (r+1)) (j : Fin (r+1+1)) (after : i.val ≤ j.val) :
      charge j*(mult^(r-i.val)*h^(-loss)) ≤ base j*endPower :=
    delayed_scalar hp small (gap i j.val after) (p j) (price (m j))
  have initial (i : Fin (r+1)) :
      amount i*(mult^(r-i.val)*h^(-loss)) ≤ fixed i*endPower := by
    dsimp only [amount,fixed]
    rw [add_mul,add_mul]
    refine add_le_add (each i i.castSucc le_rfl) ?_
    split
    · exact each i (Fin.last (r+1)) i.isLt.le
    · simp only [zero_mul,le_refl]
  have all (i : Fin (r+1)) :
      vals i (r-i.val)*h^(-loss) ≤ ((∏ k, cost i k)*fixed i)*endPower := by
    let b := fun k => cost i k*h^(-η)*h^gain
    have ne (k) : 0 ≤ b k :=
      mul_nonneg (mul_nonneg (nn _) (Real.rpow_nonneg hp.le _)) (Real.rpow_nonneg hp.le _)
    have start : vals i 0 = amount i := rfl
    have track := delayed_price_chain
      (fun k : Fin (r-i.val+1) => vals i k.val) b ne
      (fun k => (registered_fine_values_succ (cost i) h η gain (amount i) k).le)
    have paidAll : vals i (r-i.val) ≤ (∏ k, b k)*amount i := by
      change vals i (r-i.val) ≤ (∏ k, b k)*vals i 0 at track
      rwa [start] at track
    have terms : (∏ k, b k) = (∏ k, cost i k)*mult^(r-i.val) := by
      simp only [b,mult,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,mul_pow,mul_assoc]
    calc
      _ ≤ ((∏ k, b k)*amount i)*h^(-loss) :=
        mul_le_mul_of_nonneg_right paidAll (Real.rpow_nonneg hp.le _)
      _ = (∏ k, cost i k)*(amount i*(mult^(r-i.val)*h^(-loss))) := by rw [terms]; ring
      _ ≤ (∏ k, cost i k)*(fixed i*endPower) :=
        mul_le_mul_of_nonneg_left (initial i) (Finset.prod_nonneg fun k _ => nn _)
      _ = _ := (mul_assoc _ _ _).symm
  have nonnegative : 0 ≤ bill := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (Finset.prod_nonneg fun k _ => nn _)
    dsimp only [fixed,base]
    split <;> positivity
  have absorb := native_delayed_absorb (bill:=bill) (loss:=0) old err hp small (by norm_num) entered
  rw [neg_zero,Real.rpow_zero,mul_one] at absorb
  calc
    _ ≤ bill*endPower := by
      dsimp only [bill]
      rw [Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => all i
    _ ≤ bill*h^(β+3) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small
        (add_le_add le_rfl (by norm_num : (3:ℝ) ≤ 17/5))) nonnegative
    _ = h^β*(bill*h^(3:ℝ)) := by rw [Real.rpow_add hp]; ring
    _ ≤ h^β*(h^(2:ℝ)*(err:ℝ)) :=
      mul_le_mul_of_nonneg_left absorb (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [Real.rpow_add hp]; ring

section Terminal

local notation "X" => CriticalEmbedding.E n

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Only the real and imaginary sections of the measured remainder
are used for the translated jet. No bound on the norm of an angular
test is needed even when the input arrived at the last vertex. -/
theorem RegisteredFineReading.native_delayed_terminal
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J : ℕ}
    {tests : Fin 2 → V} {F : SchwartzMap X (V →L[ℝ] ℂ)} {value : ℝ}
    (positive : 0 < r)
    (read : RegisteredFineReading
      (registeredPrimaryRectangles ids N J r (Fin.last r)) tests F value)
    (c : X) (d : Pos) (U Z : Set X) :
    ForcingJet J d U Z (fun z => F ((d:ℝ)⁻¹ • (z-c))) (2*value) := by
  cases r with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ r =>
    simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
      (read.terminal_balance (le_refl J) c d).change_width
        (v:=d) (le_refl J) (subset_univ U) (subset_univ Z)

#print axioms RegisteredFineReading.native_delayed_terminal

private theorem delayed_truncated_sum {m : ℕ} (carrier : ℂ)
    (f : Fin (m+1+1) → ℂ) (hom : Fin (m+1) → ℂ)
    (link : ∀ k, hom k = carrier*(f k.castSucc-f k.succ)) :
    (∑ k : Fin m, hom k.castSucc) = carrier*(f 0-f (Fin.last m).castSucc) := by
  let u := fun i : Fin (m+1) => f i.castSucc
  calc
    _ = ∑ k : Fin m, carrier*(u k.castSucc-u k.succ) :=
      Finset.sum_congr rfl (fun k _ => link k.castSucc)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib]
      exact congrArg (fun z : ℂ => carrier*z) (sub_eq_sub_iff_add_eq_add.mpr
        ((Fin.sum_univ_castSucc u).symm.trans (Fin.sum_univ_succ u)))

/-- Truncate before the final order-`J` solve, then add the actual
remainders and bound their translated jet. At the last arrival the
sum of stresses is empty and the entire input is kept in the jet. -/
theorem native_primary_delayed_residual
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J : ℕ} {tests : Fin 2 → V}
    (positive : 0 < r)
    (seed : SchwartzMap X (V →L[ℝ] ℂ))
    (incoming : Fin (r+1) → SchwartzMap X (V →L[ℝ] ℂ))
    (sumEq : (∑ i, incoming i) = seed)
    (src : ∀ i : Fin (r+1), Fin (r-i.val+1+1) → SchwartzMap X (V →L[ℝ] ℂ))
    (hom : ∀ i : Fin (r+1), Fin (r-i.val+1) → X → V → ℂ)
    (c : X) (d : Pos) (carrier : X → ℂ)
    (first : ∀ i, src i 0 = incoming i)
    (link : ∀ i k y q, hom i k y q = carrier (c+(d:ℝ) • y)*
      (src i k.castSucc y q-src i k.succ y q))
    (cost : Fin (r+1) → ℝ)
    (last : ∀ i, RegisteredFineReading (registeredPrimaryRectangles ids N J r (Fin.last r))
      tests (src i (Fin.last (r-i.val)).castSucc) (cost i)) :
    let dst := ∑ i, src i (Fin.last (r-i.val)).castSucc
    (∀ y q, (∑ i, ∑ k : Fin (r-i.val), hom i k.castSucc y q) =
      carrier (c+(d:ℝ) • y)*(seed y q-dst y q)) ∧
    ∀ U Z : Set X, ForcingJet J d U Z (fun z => dst ((d:ℝ)⁻¹ • (z-c))) (2*∑ i, cost i) := by
  intro dst
  constructor
  · intro y q
    calc
      _ = ∑ i, carrier (c+(d:ℝ) • y)*
          (incoming i y q-src i (Fin.last (r-i.val)).castSucc y q) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [← first i]
        exact delayed_truncated_sum (m:=r-i.val) _
          (fun j => src i j y q) (fun k => hom i k y q) (fun k => link i k y q)
      _ = _ := by
        dsimp only [dst]
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,← sumEq]
        simp only [SchwartzMap.sum_apply,ContinuousLinearMap.sum_apply]
  have total (s : Finset (Fin (r+1))) :
      RegisteredFineReading (registeredPrimaryRectangles ids N J r (Fin.last r))
        tests (∑ i ∈ s, src i (Fin.last (r-i.val)).castSucc) (∑ i ∈ s, cost i) := by
    induction s using Finset.induction_on with
    | empty => simp [RegisteredFineReading]
    | @insert i s outside ih =>
      rw [Finset.sum_insert outside,Finset.sum_insert outside]
      exact RegisteredFineReading.terminal_add (last i) ih
  exact RegisteredFineReading.native_delayed_terminal positive (total Finset.univ) c d

#print axioms native_primary_delayed_residual

end Terminal

#print axioms nativeOwnerWindow
#print axioms nativeDelayedEdge
#print axioms nativeDelayedArrivalPower
#print axioms RegisteredHermiteBudget.native_delayed_arrival_gap
#print axioms nativeDelayedCut
#print axioms native_delayed_cut_le
#print axioms native_delayed_absorb
#print axioms native_delayed_terminal_tariff

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
