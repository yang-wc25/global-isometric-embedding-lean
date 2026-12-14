import CriticalEmbedding.Feedback.MaterialExecutedWidth
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# The full transport exponent on both physical bands

There is a strict excess in the executed incoming exponent above
the margin used to pick the native feedback depth. Two disjoint
parts of that excess absorb a growing signed carrier and an arbitrary
finite cost. The remaining margin pays the spatial sum at exactly the
original depth, even if the individual offsets and frequencies differ.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

local notation "Pos" => {a : ℝ // 0 < a}

/-- One real price per stage before the packet solving test. -/
def measuredBandCap (r : ℕ) (cost : ℝ≥0) (target : Pos) : ℝ :=
  fixedSourceThreshold (2*(cost:ℝ)) (blockExponent r/32000) (min (target:ℝ) 1)

theorem measuredBandCap_pos (r : ℕ) (cost : ℝ≥0) (target : Pos) :
    0 < measuredBandCap r cost target :=
  (fixedSourceThreshold_spec (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) cost.property)
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 32000))
    (lt_min target.property zero_lt_one)).1

private theorem band_credit {a x ε y : ℝ} (r : ℕ)
    (pos : 0 < a) (small : a ≤ 1) (label : blockExponent r ≤ y)
    (previous : x ≤ blockExponent r*((64/129)*(1+1/4096)))
    (installed : ε = blockExponent r/2048) :
    let u := a^(blockExponent r/32000)
    Real.sqrt (a^y) ≤ a^(physicalFeedbackMargin r)*(u*u)*(a^x*a^ε) := by
  intro u
  dsimp only [u]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,← Real.rpow_add pos,
      ← Real.rpow_add pos,← Real.rpow_add pos,← Real.rpow_add pos]
  apply Real.rpow_le_rpow_of_exponent_ge pos small
  unfold physicalFeedbackMargin
  linarith only [previous,installed,label,blockExponent_pos r]

private theorem band_cost {a b w m : ℝ} {r : ℕ} (cost : ℝ≥0) (target : Pos)
    (positive : 0 < a) (small : a ≤ 1) (hb : 0 < b)
    (credit : w ≤ a^(physicalFeedbackMargin r)*
      (a^(blockExponent r/32000)*a^(blockExponent r/32000))*b)
    (speed : |m| ≤ a^(-(blockExponent r/32000))) (paid : a ≤ measuredBandCap r cost target) :
    (w/b)*(1+|m|)*(cost:ℝ) ≤ a^(physicalFeedbackMargin r)*min (target:ℝ) 1 := by
  have hp := div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 32000)
  have nn : 0 ≤ 2*(cost:ℝ) := mul_nonneg (by norm_num) cost.property
  let u := a^(blockExponent r/32000)
  have live : 0 < u := Real.rpow_pos_of_pos positive _
  have unit : u ≤ 1 := Real.rpow_le_one positive.le small hp.le
  have front : (1+|m|)*u ≤ 2 := by
    rw [Real.rpow_neg positive.le] at speed
    have bound : |m| * u ≤ 1 := (mul_le_mul_of_nonneg_right speed live.le).trans_eq
      (inv_mul_cancel₀ live.ne')
    rw [add_mul,one_mul]
    exact (add_le_add unit bound).trans_eq (by norm_num)
  have amount : u*(2*(cost:ℝ)) ≤ min (target:ℝ) 1 := by
    have cap := fixedSourceThreshold_spec nn hp (lt_min target.property zero_lt_one)
    have price := cap.2.2 a 1 positive paid zero_lt_one le_rfl 1 le_rfl (2*(cost:ℝ)) nn le_rfl
    rw [one_mul,pow_one] at price
    exact price
  let gain := a^(physicalFeedbackMargin r)
  have hg : 0 ≤ gain := Real.rpow_nonneg positive.le _
  have ratio : w/b ≤ gain*(u*u) := (div_le_iff₀ hb).mpr credit
  calc
    _ ≤ gain*(u*u)*(1+|m|)*(cost:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio (by positivity)) cost.property
    _ = gain*(u*(cost:ℝ))*((1+|m|)*u) := by ring
    _ ≤ gain*(u*(cost:ℝ))*2 := mul_le_mul_of_nonneg_left front
      (mul_nonneg hg (mul_nonneg live.le cost.property))
    _ = gain*(u*(2*(cost:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left amount hg

variable {n t r : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : Pos} {hs : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ guard : ℝ} {β cap : ℕ → ℝ}
  {prev p : PhysicalIterationState (n:=n) (M:=M)}

/-- Both actual widths and every smaller width receive the same margin
on the attained smoothing buffer. The proof also applies after a repeat. -/
theorem PhysicalFiniteStep.measured_band_decay
    (edge : PhysicalFiniteStep ag c s hs blocks g Fstar σ β cap guard t prev p)
    (index : r = t ∨ r = t+1) (fine : 2*β t ≤ blockExponent t/4096)
    (exp : (blocks r).ε = blockExponent r/2048)
    (cost : ℝ≥0) (target : Pos)
    (admitted : p.amplitude ≤ measuredBandCap r cost target) :
    let b := p.width*p.amplitude^(blocks r).ε
    ∀ y : ℝ, blockExponent r ≤ y → ∀ w : Pos, (w:ℝ) ≤ Real.sqrt (p.amplitude^y) →
    ∀ m : ℝ, |m| ≤ p.amplitude^(-(blockExponent r/32000)) →
      ((w:ℝ)/b)*(1+|m|)*(cost:ℝ) ≤
        p.amplitude^(physicalFeedbackMargin r)*min (target:ℝ) 1 := by
  intro b y label w fits m speed
  have inherited := edge.exponent.trans_le (previousExponentBound index fine)
  have credit := band_credit r p.positive p.small.le label inherited exp
  have positive : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  exact band_cost cost target p.positive p.small.le positive (fits.trans credit) speed admitted

/-- Multiplication at the preselected depth is valid with different
charges at different offsets. The spatial loss is paid only once. -/
theorem transport_product_after_spatial_loss (n r : ℕ) (a : ℝ)
    (pos : 0 < a) (small : a ≤ 1) (loss desired : ℝ) (balance : desired+loss ≤ 4)
    (factor : Fin (nativeGridFeedbackDepth n r+1) → ℝ) (nonneg : ∀ i, 0 ≤ factor i)
    (bounded : ∀ i, factor i ≤ a^(physicalFeedbackMargin r)) :
    a^(-loss)*(∏ i, factor i) ≤ a^desired := by
  let count := nativeGridFeedbackDepth n r+1
  have paid : desired+loss ≤ physicalFeedbackMargin r*(count:ℝ) := by
    rw [mul_comm]
    exact balance.trans (nativeGridFeedbackDepth_spec n r).1.le
  have amount : (∏ i, factor i) ≤ a^(desired+loss) := calc
    _ ≤ ∏ _i : Fin count, a^(physicalFeedbackMargin r) :=
      Finset.prod_le_prod₀ (fun i _ ↦ nonneg i) (fun i _ ↦ bounded i)
    _ = (a^(physicalFeedbackMargin r))^count := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = a^(physicalFeedbackMargin r*(count:ℝ)) :=
      (Real.rpow_mul_natCast pos.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge pos small paid
  refine (mul_le_mul_of_nonneg_left amount (Real.rpow_nonneg pos.le (-loss))).trans_eq ?_
  rw [← Real.rpow_add pos]
  exact congrArg (fun x : ℝ ↦ a^x) (by ring)

#print axioms measuredBandCap_pos
#print axioms PhysicalFiniteStep.measured_band_decay
#print axioms transport_product_after_spatial_loss
end CriticalEmbedding.Convergence
end
