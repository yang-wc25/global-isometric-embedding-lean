import CriticalEmbedding.Feedback.PhysicalHistoryMean

/-! A numerical reserve for the actual signed history.

Both the zeroth reserve and the width ratio are explicit functions of
previously purchased scalar bounds. Neither chooses a Gaussian family,
a physical state, angular nodes, or a new intensity. The original
history is nonnegative on the whole domain, has a quantitative floor
on every guard plateau, and has a common upper bound for sampling. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback

def historyReserveBase (head floor : ℝ) : ℝ := (head+1)/floor

def historyReserveRatio {degree : ℕ} (fee : Fin degree → ℝ) : ℝ :=
  min 1 (1/(2*((∑ j, fee j)+1)))

theorem history_reserve_base {head floor : ℝ} (hh : 0 ≤ head) (hf : 0 < floor) :
    0 ≤ historyReserveBase head floor ∧
      head+1 = historyReserveBase head floor * floor := by
  exact ⟨div_nonneg (by linarith only [hh]) hf.le,
    (div_mul_cancel₀ (head+1) hf.ne').symm⟩

theorem history_reserve_ratio {degree : ℕ} (fee : Fin degree → ℝ)
    (nn : ∀ j, 0 ≤ fee j) :
    0 < historyReserveRatio fee ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ historyReserveRatio fee →
        s ≤ 1 ∧ s*(∑ j, fee j) ≤ 1/2 := by
  have sum : 0 ≤ ∑ j, fee j := Finset.sum_nonneg (fun j _ => nn j)
  have den : 0 < 2*((∑ j, fee j)+1) := by linarith only [sum]
  refine ⟨lt_min zero_lt_one (one_div_pos.mpr den),?_⟩
  intro s ns small
  have one : s ≤ 1 := small.trans (min_le_left ..)
  have bound : s ≤ 1/(2*((∑ j, fee j)+1)) := small.trans (min_le_right ..)
  have paid := (le_div_iff₀ den).mp bound
  exact ⟨one,by nlinarith only [paid,ns]⟩

#print axioms history_reserve_base
#print axioms history_reserve_ratio

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M))

/-- Use the same signed polynomial as in `history_positive`. Its upper
bound also keeps the original guard and positive angular weight. -/
theorem history_intensity_upper (C : ℝ) (degree : ℕ) (w d : Pos)
    (narrow : (d:ℝ) ≤ w) {head ceiling : ℝ}
    (nc : 0 ≤ C) (hh : 0 ≤ head) (nu : 0 ≤ ceiling)
    (fee : Fin degree → ℝ)
    (small : (d:ℝ)/(w:ℝ) * (∑ j, fee j) ≤ 1/2)
    (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count)
    (guard : ((A z).guard b)^2 ≤ 1)
    (weight : ((A z).menu b).positiveWeight l ≤ ceiling)
    (base : |G.signedPart pol T C 0 z b l| ≤ head)
    (tail : ∀ j : Fin degree,
      |(w:ℝ)^(j.val+1)*G.signedPart pol T C (j.val+1) z b l| ≤ fee j) :
    G.historyIntensity pol T C degree d z b l ≤ C*ceiling+head+1/2 := by
  have sum := (signed_tail_price w d narrow _ fee tail).trans small
  have core : C*((A z).guard b)^2*((A z).menu b).positiveWeight l ≤ C*ceiling := by
    have shrink : C*((A z).guard b)^2 ≤ C := mul_le_of_le_one_right nc guard
    exact mul_le_mul shrink weight (((A z).menu b).positiveWeight_pos l).le nc
  rw [G.intensity_formula]
  linarith only [core,(abs_le.mp base).2,(abs_le.mp sum).2]

#print axioms history_intensity_upper

/-- The price and admissible width ratio are computed before evaluating
the signed history. Zero guards and a degree-zero history are included. -/
theorem prepaid_history_intensity (degree : ℕ) (w d : Pos)
    (head floor ceiling : ℝ) (hh : 0 ≤ head) (hf : 0 < floor) (nu : 0 ≤ ceiling)
    (fee : Fin degree → ℝ) (nn : ∀ j, 0 ≤ fee j)
    (small : (d:ℝ)/(w:ℝ) ≤ historyReserveRatio fee)
    (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count)
    (plateau : (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ((A z).guard b)^2 ≤ 1)
    (weight : ((A z).menu b).positiveWeight l ∈ Icc floor ceiling)
    (base : |G.signedPart pol T (historyReserveBase head floor) 0 z b l| ≤ head)
    (tail : ∀ j : Fin degree,
      |(w:ℝ)^(j.val+1)*G.signedPart pol T (historyReserveBase head floor)
        (j.val+1) z b l| ≤ fee j) :
    G.historyIntensity pol T (historyReserveBase head floor) degree d z b l ∈
      Icc (0:ℝ) (historyReserveBase head floor*ceiling+head+1/2) ∧
    ((A z).guard b = 1 →
      1/2 ≤ G.historyIntensity pol T (historyReserveBase head floor) degree d z b l) := by
  have bound := (history_reserve_ratio fee nn).2 ((d:ℝ)/(w:ℝ))
    (div_nonneg d.property.le w.property.le) small
  have narrow := (div_le_one w.property).mp bound.1
  have initial := history_reserve_base hh hf
  have positive := G.history_positive pol T (historyReserveBase head floor) degree w d narrow
    initial.1 initial.2.le fee bound.2 z b l plateau weight.1 base tail
  have upper := G.history_intensity_upper pol T (historyReserveBase head floor) degree w d narrow
    initial.1 hh nu fee bound.2 z b l guard weight.2 base tail
  exact ⟨⟨positive.1,upper⟩,positive.2⟩

#print axioms prepaid_history_intensity

/-- This is the global nonnegative weight consumed by physical sheet
sampling. The native Jacobian and mark scalar are not discarded. -/
theorem prepaid_history_weights (degree : ℕ) (w d : Pos)
    (head floor ceiling : ℝ) (hh : 0 ≤ head) (hf : 0 < floor) (nu : 0 ≤ ceiling)
    (fee : Fin degree → ℝ) (nn : ∀ j, 0 ≤ fee j)
    (small : (d:ℝ)/(w:ℝ) ≤ historyReserveRatio fee)
    (plateau : ∀ (z : «D».domain) b, (A z).mask b ≠ 0 → (A z).guard b = 1)
    (guard : ∀ (z : «D».domain) b, ((A z).guard b)^2 ≤ 1)
    (weight : ∀ (z : «D».domain) b l, ((A z).menu b).positiveWeight l ∈ Icc floor ceiling)
    (base : ∀ (z : «D».domain) b l,
      |G.signedPart pol T (historyReserveBase head floor) 0 z b l| ≤ head)
    (tail : ∀ (z : «D».domain) b l, ∀ j : Fin degree,
      |(w:ℝ)^(j.val+1)*G.signedPart pol T (historyReserveBase head floor)
        (j.val+1) z b l| ≤ fee j)
    (gain : ∀ a : I, ∀ x ∈ «D».domain, ∀ θ : Kθ,
      0 ≤ G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight) :
    (∀ (z : «D».domain) b l,
      G.historyIntensity pol T (historyReserveBase head floor) degree d z b l ∈
        Icc (0:ℝ) (historyReserveBase head floor*ceiling+head+1/2)) ∧
    (∀ a x θ, 0 ≤ G.historyWeight pol T (historyReserveBase head floor) degree a d x θ) := by
  have bounds (z : «D».domain) (b : Fin (A z).count) (l : Fin ((A z).menu b).count) :=
    (G.prepaid_history_intensity pol T degree w d head floor ceiling hh hf nu fee nn small
      z b l (plateau z b) (guard z b) (weight z b l) (base z b l) (tail z b l)).1
  exact ⟨bounds,G.history_weight_nonnegative pol T (historyReserveBase head floor) degree d
    (fun z b l => (bounds z b l).1) gain⟩

#print axioms prepaid_history_weights
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
