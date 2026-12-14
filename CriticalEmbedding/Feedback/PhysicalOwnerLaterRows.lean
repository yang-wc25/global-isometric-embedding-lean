import CriticalEmbedding.Feedback.PhysicalOwnerAngles
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows

/-! The later weight in a mixed product already has a paid full
velocity table. Read its zero jet without discarding the mean slot.
The price still contains the original spatial and width losses. -/
noncomputable section
open Set Function IsManifold Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical InnerProductSpace
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Register" => ((ℕ⊕ℕ) →₀ ℤ)
local notation "Form" => ChartForm X


variable {κ idx : Type*} [DecidableEq κ]
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_later_rows (site : MixedPhysicalSite κ idx n M) (V : MixedPhysicalWeight κ n M)
    (o : idx) (z : X) {N d : ℕ} {w : Pos} {rate : ForcingSeedRate} {τ : ℝ}
    (window : site.observedVelocityWindow V o N w rate τ d z) (v : X) (unit : ‖v‖ ≤ 1) :
    let T := WeightCarrierTable.integer V.weight V.label (site.phase o) (site.wavelength o)
    let row := realVelocityCoefficients T (site.chart o) z v
    let fee := rate.value site.amplitude site.δ τ d
    (∑ i, ‖(row i).1‖) ≤ fee ∧ (∑ i, ‖(row i).2‖) ≤ fee := by
  intro T row fee
  obtain ⟨O,cost,_,_,_,prices,bill⟩ := window
  let ops := fun i => fullIntegerVelocityOperators T (site.chart o) z i
  have atZero (L : X → (X →L[ℝ] Y)) (c : ℝ) (h : ForcingJet N w O {z} L c) :
      ‖L z v‖ ≤ c := by
    have low : ‖L z‖ ≤ c := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        h.budget.2.2 0 (Nat.zero_le N) z (mem_singleton z)
    exact ((L z).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) unit).trans low)
  have both (i : Option (Fin V.weight.count)) :
      ‖(row i).1‖ ≤ cost i ∧ ‖(row i).2‖ ≤ cost i := by
    have same : (ops i).1 v = (row i).1 ∧ (ops i).2 v = (row i).2 := by
      have a := fullIntegerVelocityOperators_apply T (site.chart o) z v i
      exact ⟨congrArg Prod.fst a,congrArg Prod.snd a⟩
    rw [← same.1,← same.2]
    exact ⟨atZero _ _ (prices i).1,atZero _ _ (prices i).2⟩
  exact ⟨(Finset.sum_le_sum (fun i _ => (both i).1)).trans bill.bound,
    (Finset.sum_le_sum (fun i _ => (both i).2)).trans bill.bound⟩

#print axioms owner_later_rows
end CriticalEmbedding.Feedback.PhysicalBand
