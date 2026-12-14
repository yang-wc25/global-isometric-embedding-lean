import CriticalEmbedding.Feedback.HistoryParameterReserve

/-! # Count and harmonic growth on the original stage budget

The inventory pays one copy of the active addresses and the full
source. Its first returned word also dominates the repeated angular
window cost. After these two charges at most half the movement margin
is consumed. The same threshold pays the measured strain error.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_return_inventory
    {κ «ι» M : Type*} {S : Type} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M] [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (basis : Module.Basis (Fin n) ℝ (E n))
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let d := nativeGridFeedbackDepth n r
    let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis m d raw cost count
    let par := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m raw cost count
    let τ := par.β+par.η
    ∀ extra : ℝ≥0, extra ≤ ((2*d+3:ℕ):ℝ≥0) →
      (cost.primaryCount.loss:ℝ)*τ +
        (((book.1 i).positiveRate.loss:ℝ)+(extra:ℝ))*τ ≤ 1/80 := by
  intro d book par τ extra small
  let fees := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m raw cost count
  have base := physicalSamplingParameters_fee n r Finset.univ fees (Finset.mem_univ i)
  change (((i.val+2:ℕ):ℝ)*(cost.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*τ ≤ 1/160 at base
  have total := physicalSamplingParameters_total_fee n r (feedbackLossTotal Finset.univ fees)
    (feedbackLossTotal_nonneg Finset.univ fees)
  change feedbackLossTotal Finset.univ fees*τ ≤ 1/160 at total
  have tn : 0 ≤ τ := add_nonneg par.beta_pos.le par.eta_pos.le
  have size : (2*d+3:ℕ) ≤ quarticFeedbackBase m d (0:Fin 2).castSucc+2 := by
    change 2*d+3 ≤ m+(2-0)*(d+1)+2
    omega
  have charged : (extra:ℝ) ≤ feedbackLossTotal Finset.univ fees := by
    apply le_trans _ (history_return_loss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j β basis r m raw cost count)
    have h := NNReal.coe_le_coe.mpr small
    rw [NNReal.coe_natCast] at h
    exact h.trans (Nat.cast_le.mpr size)
  have factor : (1:ℝ) ≤ ((i.val+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i.val+2 by omega)
  have one : ((cost.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*τ ≤ 1/160 :=
    (mul_le_mul_of_nonneg_right (add_le_add
      (le_mul_of_one_le_left cost.primaryCount.loss.property factor) le_rfl) tn).trans base
  change (cost.primaryCount.loss:ℝ)*τ + (((book.1 i).loss:ℝ)+(extra:ℝ))*τ ≤ 1/80
  linarith only [one,(mul_le_mul_of_nonneg_right charged tn).trans total]

#print axioms history_return_inventory

def historyReturnDecay (i : Fin 3) : ℝ := 2+1/8+1/40-((i.succ.val:ℝ)+1)/2

private theorem history_return_discount {h c gap : ℝ}
    (positive : 0 < h) (small : h ≤ 1) (nn : 0 ≤ c)
    (early : h ≤ fixedSourceThreshold c (1/80) 1) (reserve : 1/80 ≤ gap) :
    c*h^gap ≤ 1 := by
  have bought := (fixedSourceThreshold_spec nn (by norm_num : (0:ℝ) < 1/80) zero_lt_one).2.2
    h 1 positive early zero_lt_one le_rfl 1 le_rfl c nn le_rfl
  rw [one_mul,pow_one,mul_comm] at bought
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge positive small reserve) nn).trans bought

theorem history_return_harmonic_gate
    (count source : ForcingSeedRate) (i : Fin 3) (price : ℝ≥0) :
    ∃ limit : Pos, ∀ h δ τ : ℝ, 0 < h → h ≤ (limit:ℝ) → 0 ≤ δ → 0 ≤ τ →
    ∀ extra : ℝ≥0, (count.loss:ℝ)*τ + ((source.loss:ℝ)+(extra:ℝ))*τ ≤ 1/80 →
    ∀ number : ℕ, count.Pays h δ τ 0 (number:ℝ) →
    let velocity := (source.times ⟨price,extra⟩).value h δ τ i.succ.val
    let error := (price:ℝ)*h^(historyReturnDecay i)
    let scale := (Real.sqrt h)^(i.succ.val+1)
    (number:ℝ)*(scale*velocity) ≤ h^(((i.succ.val:ℝ)+1)/2-1/40)*δ^(-3*(i.succ.val:ℝ)/2) ∧
      (number:ℝ)*(scale*error) ≤ h^(2+1/8:ℝ) := by
  let a := (count.coefficient:ℝ)
  let b := (source.coefficient:ℝ)*(price:ℝ)
  have pos := fixedSourceThreshold_spec (show 0 ≤ a*b by unfold a b;positivity)
    (by norm_num : (0:ℝ) < 1/80) zero_lt_one
  have err := fixedSourceThreshold_spec (show 0 ≤ a*(price:ℝ) by unfold a;positivity)
    (by norm_num : (0:ℝ) < 1/80) zero_lt_one
  refine ⟨⟨_,lt_min pos.1 err.1⟩,?_⟩
  intro h δ τ hp entry dn tn extra paid number bill velocity error scale
  have ep := entry.trans (min_le_left _ _)
  have ee := entry.trans (min_le_right _ _)
  have small := ep.trans pos.2.1.le
  let L := (count.loss:ℝ)*τ
  let R := ((source.loss:ℝ)+(extra:ℝ))*τ
  let q := ((i.succ.val:ℝ)+1)/2
  have n : (number:ℝ) ≤ a*h^(-L) := by
    simpa only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,
      mul_one,neg_mul,L,a] using bill.bound
  have sq : scale = h^q := by
    unfold scale q
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    push_cast
    congr 1
    ring
  have power (K J c : ℝ) (hk : 0 ≤ K)
      (early : h ≤ fixedSourceThreshold (a*K) (1/80) 1)
      (room : 1/80 ≤ -L+q+J-c) :
      (number:ℝ)*(scale*(K*h^J)) ≤ h^c := by
    rw [sq]
    have cut := history_return_discount hp small
      (mul_nonneg count.coefficient.property hk) early room
    calc
      _ ≤ a*h^(-L)*(h^q*(K*h^J)) := mul_le_mul_of_nonneg_right n (by positivity)
      _ = (a*K*h^(-L+q+J-c))*h^c := by
        rw [mul_assoc (a*K),← Real.rpow_add hp,sub_add_cancel,
          Real.rpow_add hp,Real.rpow_add hp]
        ring
      _ ≤ h^c := mul_le_of_le_one_left (by positivity) cut
  constructor
  · have vel : velocity = (b*h^(-R))*δ^(-3*(i.succ.val:ℝ)/2) := by
      simp only [velocity,ForcingSeedRate.value,ForcingSeedRate.times,NNReal.coe_mul,
        NNReal.coe_add,b,R,neg_mul]
    rw [vel,← mul_assoc scale,← mul_assoc]
    have margin : 1/80 ≤ -L+q+(-R)-(q-1/40) := by
      change L+R ≤ 1/80 at paid
      linarith only [paid]
    exact mul_le_mul_of_nonneg_right (power b (-R) (q-1/40) (by unfold b;positivity) ep margin)
      (Real.rpow_nonneg dn _)
  · refine power (price:ℝ) (historyReturnDecay i) (2+1/8) price.property ee ?_
    have rn : 0 ≤ R := mul_nonneg (add_nonneg source.loss.property extra.property) tn
    change L+R ≤ 1/80 at paid
    change 1/80 ≤ -L+q+(2+1/8+1/40-q)-(2+1/8)
    linarith only [paid,rn]

#print axioms historyReturnDecay
#print axioms history_return_harmonic_gate

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
