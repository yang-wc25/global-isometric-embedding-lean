import CriticalEmbedding.Feedback.PurchasedGramClocks

/-!
# Costs of ordered products at the two visit scales

The charges on the left and right may come from different visit bands.
Only the positive common amplitude factors are removed. No individual
slot price or measured field is divided out.
-/

noncomputable section
open Set Function Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Correction.Phase1
variable {κ M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Label" => κ →₀ ℤ
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The mean is one of the actual slots in the sum. -/
def PurchasedBandMass {count : ℕ} (R : ForcingSeedRate) (h δ τ : ℝ)
    (d : ℕ) (α : ℝ) (a : Option (Fin count) → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ R.Pays h δ τ d ((∑ i, a i)/α)

/-- A common envelope for the full list can be built by adding
the prices of the early and late lists on the same support. -/
theorem purchased_band_full_mass {count : ℕ} {U V : ForcingSeedRate}
    {h δ τ α β : ℝ} {d : ℕ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ)
    (hτ : 0 ≤ τ) (bp : 0 < β) (order : β ≤ α)
    {a b : Option (Fin count) → ℝ}
    (early : PurchasedBandMass U h δ τ d α a)
    (late : PurchasedBandMass V h δ τ d β b) :
    PurchasedBandMass (U.plus V) h δ τ d α (a+b) := by
  have bn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => late.1 i)
  have paid := late.2.down (div_nonneg bn (bp.le.trans order))
    (div_le_div_of_nonneg_left bn bp order)
  refine ⟨fun i => add_nonneg (early.1 i) (late.1 i),?_⟩
  simp only [Pi.add_apply,Finset.sum_add_distrib,add_div]
  exact early.2.add hh small hδ hτ paid

variable {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  {pc : WeightCarrierTable C}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (kc : LiftedWeightCarriers pc (κ →₀ ℤ))

theorem purchased_gram_rate (N : ℕ) (m : Label)
    {p : Option (Fin A.count) → ℝ} {q : Option (Fin B.count) → ℝ}
    {h δ τ α β : ℝ} (hh : 0 < h) (hδ : 0 < δ) (ap : 0 < α) (bp : 0 < β)
    {R T : ForcingSeedRate} {a b : ℕ}
    (u : PurchasedBandMass R h δ τ a α p) (v : PurchasedBandMass T h δ τ b β q) :
    (seedGramRate N R T).Pays h δ τ (a+b)
      (integerGramSourcePrice ka kb N p q m / (α*β)) := by
  let two : ℝ≥0 := 2*(2:ℝ≥0)^N
  have c : (ForcingSeedRate.fixed two).Pays h δ τ 0 (2*(2:ℝ)^N) :=
    ForcingSeedRate.fixed_pays (by positivity) (by simp [two])
  have acc := (c.mul hh hδ u.2).mul hh hδ v.2
  have raw := integerGramSourcePrice_le_slot_mass ka kb N p q u.1 v.1 m
  have pos := (mul_pos ap bp).le
  have bound : integerGramSourcePrice ka kb N p q m / (α*β) ≤
      (2*(2:ℝ)^N)*((∑ i,p i)/α)*((∑ j,q j)/β) := by
    rw [← mul_div_assoc,div_mul_div_comm]
    exact div_le_div_of_nonneg_right raw.2 pos
  simpa only [Nat.zero_add,seedGramRate,two] using acc.down (div_nonneg raw.1 pos) bound

/-- The fourth row uses the two orders of the cubic cross term
and just one ordered square of the second field. -/
def purchasedOrderedRate (N : ℕ) (U U' V V' W W' : ForcingSeedRate) : Fin 3 → ForcingSeedRate
  | 0 => seedGramRate N U U'
  | 1 => (seedGramRate N U V').plus (seedGramRate N V U')
  | 2 => ((seedGramRate N U W').plus (seedGramRate N W U')).plus (seedGramRate N V V')

theorem purchased_ordered_rate (N : ℕ) (i : Fin 3) (m : Label)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ)
    {h δ τ α β : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (ap : 0 < α) (bp : 0 < β)
    {U U' V V' W W' : ForcingSeedRate}
    (ua : PurchasedBandMass U h δ τ 0 α a) (ua' : PurchasedBandMass U' h δ τ 0 β a')
    (vb : 1 ≤ i.val → PurchasedBandMass V h δ τ 1 α b)
    (vb' : 1 ≤ i.val → PurchasedBandMass V' h δ τ 1 β b')
    (wc : 2 ≤ i.val → PurchasedBandMass W h δ τ 2 α c)
    (wc' : 2 ≤ i.val → PurchasedBandMass W' h δ τ 2 β c') :
    (purchasedOrderedRate N U U' V V' W W' i).Pays h δ τ i.val
      (purchasedOrderedPrice ka kb kc N a a' b b' c c' m i / (α*β)) := by
  fin_cases i
  · exact purchased_gram_rate ka ka N m hh hδ ap bp ua ua'
  · have x := purchased_gram_rate ka kb N m hh hδ ap bp ua (vb' (by decide))
    have y := purchased_gram_rate kb ka N m hh hδ ap bp (vb (by decide)) ua'
    simp only [purchasedOrderedRate,purchasedOrderedPrice,add_div]
    exact x.add hh small hδ hτ y
  · have x := purchased_gram_rate ka kc N m hh hδ ap bp ua (wc' (by decide))
    have y := purchased_gram_rate kc ka N m hh hδ ap bp (wc (by decide)) ua'
    have z := purchased_gram_rate kb kb N m hh hδ ap bp (vb (by decide)) (vb' (by decide))
    simp only [purchasedOrderedRate,purchasedOrderedPrice,add_div]
    exact (x.add hh small hδ hτ y).add hh small hδ hτ z

def purchasedFoldedRate (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (T : ℝ≥0)
    (cut U U' V V' W W' : ForcingSeedRate) (i : Fin 3) : ForcingSeedRate :=
  let Q := purchasedOrderedRate N U U' V V' W W' i
  let fee := (2:ℝ)^N*‖integerFeedbackStressRead j‖*forcingTransitionPrice (T:ℝ) N
  ((ForcingSeedRate.fixed fee.toNNReal).times cut).times (Q.plus Q)

theorem purchased_folded_rate_same (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (T : ℝ≥0)
    (cut U V W : ForcingSeedRate) (i : Fin 3) :
    purchasedFoldedRate j N T cut U U V V W W i = foldedPhysicalSeedRate j N T cut U V W i := by
  fin_cases i <;> rfl

/-- The exact price of the two signed rows includes the original
cutoff, both signs, and the full tensor transition. -/
theorem purchased_folded_rate (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (i : Fin 3) (m : Label)
    (a a' : Option (Fin A.count) → ℝ) (b b' : Option (Fin B.count) → ℝ)
    (c c' : Option (Fin C.count) → ℝ) (T : ℝ≥0) (P : ℝ)
    {h δ τ α β : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (ap : 0 < α) (bp : 0 < β)
    {cut U U' V V' W W' : ForcingSeedRate} (maskPaid : cut.Pays h δ τ 0 P)
    (ua : PurchasedBandMass U h δ τ 0 α a) (ua' : PurchasedBandMass U' h δ τ 0 β a')
    (vb : 1 ≤ i.val → PurchasedBandMass V h δ τ 1 α b)
    (vb' : 1 ≤ i.val → PurchasedBandMass V' h δ τ 1 β b')
    (wc : 2 ≤ i.val → PurchasedBandMass W h δ τ 2 α c)
    (wc' : 2 ≤ i.val → PurchasedBandMass W' h δ τ 2 β c') :
    (purchasedFoldedRate j N T cut U U' V V' W W' i).Pays h δ τ i.val
      (purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P / (α*β)) := by
  have price (l : Label) := purchased_ordered_rate ka kb kc N i l a a' b b' c c'
    hh small hδ hτ ap bp ua ua' vb vb' wc wc'
  let fee := (2:ℝ)^N*‖integerFeedbackStressRead j‖*forcingTransitionPrice (T:ℝ) N
  have t0 : 0 ≤ forcingTransitionPrice (T:ℝ) N := by
    unfold forcingTransitionPrice packetTransportPrice
    positivity
  have c0 : 0 ≤ fee := mul_nonneg (mul_nonneg (by positivity) (ContinuousLinearMap.opNorm_nonneg _)) t0
  have fixed : (ForcingSeedRate.fixed fee.toNNReal).Pays h δ τ 0 fee :=
    ForcingSeedRate.fixed_pays c0 (by rw [Real.coe_toNNReal _ c0])
  have both := (price m).add hh small hδ hτ (price (-m))
  have all := (fixed.mul hh hδ maskPaid).mul hh hδ both
  let Q := purchasedOrderedPrice ka kb kc N a a' b b' c c'
  have eq : fee*P*(Q m i/(α*β)+Q (-m) i/(α*β)) =
      purchasedFoldedPrice ka kb kc j N a a' b b' c c' m i T P / (α*β) := by
    dsimp only [purchasedFoldedPrice,Q,fee]
    ring
  rw [← eq]
  simpa only [Nat.zero_add,purchasedFoldedRate,fee] using all

/-- Joining the full-late and late-early terms preserves a single
late factor. This includes the ordered late-late pair through the
first term. -/
theorem purchased_tail_rate {R T : ForcingSeedRate} {h δ τ α β x y : ℝ} {d : ℕ}
    (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (left : R.Pays h δ τ d (x/(α*β))) (right : T.Pays h δ τ d (y/(β*α))) :
    (R.plus T).Pays h δ τ d ((x+y)/(α*β)) := by
  rw [mul_comm β α] at right
  rw [add_div]
  exact left.add hh small hδ hτ right

theorem purchased_ordered_exponent {R : ForcingSeedRate} {h δ τ a b x : ℝ} {d : ℕ}
    (hh : 0 < h) (p : R.Pays h δ τ d (x/(h^a*h^b))) :
    0 ≤ x ∧ x ≤ R.value h δ τ d*h^(a+b) := by
  have pos := mul_pos (Real.rpow_pos_of_pos hh a) (Real.rpow_pos_of_pos hh b)
  rw [Real.rpow_add hh]
  refine ⟨?_,(div_le_iff₀ pos).mp p.bound⟩
  simpa only [zero_mul] using (le_div_iff₀ pos).mp p.nonneg

#print axioms PurchasedBandMass
#print axioms purchased_band_full_mass
#print axioms purchasedOrderedRate
#print axioms purchased_gram_rate
#print axioms purchased_ordered_rate
#print axioms purchasedFoldedRate
#print axioms purchased_folded_rate_same
#print axioms purchased_folded_rate
#print axioms purchased_tail_rate
#print axioms purchased_ordered_exponent

end CriticalEmbedding.Convergence
end
