import CriticalEmbedding.Feedback.GroundCarrier
import CriticalEmbedding.Feedback.HistoryGermVelocity
import CriticalEmbedding.Feedback.HistoryVelocityGate

/-! # Native velocities after both physical weights

Keep the exact slot, table, and Hermite functions. The scale of the
two square roots is charged against the full observation order in
a single application of the preselected velocity threshold.
-/

noncomputable section
open Set Function Metric Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Endpoint Installation Convergence.Smoothing Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {n stage levels : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_measured_velocity (par : PhysicalFeedbackParameters n stage)
    (m depth : ℕ) (freq : ℝ) (base atom : Fin levels → ℝ) (an : ∀ t, 0 ≤ atom t) :
    let J := quarticFeedbackOrder m depth
    let τ := par.β+par.η
    ∃ limit : Pos, (limit:ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ limit →
      ∀ (t : Fin levels) (w : Pos) (s mass : ℝ), s ≤ 1 →
      mass ≤ (((w:ℝ)*h^par.β)/(w:ℝ))^n*atom t →
      0 ≤ base t → ∀ C : ℝ≥0, 1 ≤ C →
      ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W)
        (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M →
      ∀ (j : Fin W.count) (v : Pos) (c : X) (ξ : StrongDual ℝ X)
        (O Z : Set X) (f g : M → Y),
      let d := registeredPrimaryWidth w
      let fee := h^(-((J:ℝ≥0):ℝ)*τ)*(C:ℝ)
      ‖ξ‖ ≤ freq → (d:ℝ) ≤ 1 → (v:ℝ) ≤ d →
      IsOpen O → Z ⊆ O → O ⊆ e.target →
      (∀ z ∈ Z, tab.phase j =ᶠ[𝓝 z] doubleVisitPhase d c ξ) →
      W.realField j = Real.sqrt s • Real.sqrt mass • f →
      W.imagField j = Real.sqrt s • Real.sqrt mass • g →
      SlowPair J d c ξ O (f ∘ (e.symm : X → M)) (g ∘ (e.symm : X → M)) (base t*h^(-par.η)) →
      ∀ N ≤ J, ∃ V : Set X, IsOpen V ∧ Z ⊆ V ∧ V ⊆ e.target ∧
        ForcingJet N v V Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).1) fee ∧
        ForcingJet N v V Z (fun y => (fullIntegerVelocityOperators tab e y (some j)).2) fee := by
  intro J τ
  obtain ⟨limit,small,paid⟩ := history_velocity_gate par m depth freq base atom an
  refine ⟨limit,small,?_⟩
  intro h hp cut t w s mass amp amount bn C one W tab e he j v c ξ O Z f g d fee
    hf short fit op hit target germ re im pair N low
  let gain := Real.sqrt s*Real.sqrt mass
  let K := gain*(base t*h^(-par.η))
  have ng : 0 ≤ gain := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have nn : 0 ≤ K := mul_nonneg ng (mul_nonneg bn (Real.rpow_nonneg hp.le _))
  have saved : SlowPair J d c ξ O (W.realField j ∘ (e.symm : X → M))
      (W.imagField j ∘ (e.symm : X → M)) K := by
    rw [re,im,smul_smul,smul_smul]
    exact history_weighted_slow op pair ng
  obtain ⟨V,opened,inside,locality,left,right⟩ :=
    history_velocity_germ tab e he j hf nn short fit op hit target germ saved N low
  have cap := paid h hp cut t w s mass amp amount bn ((norm_nonneg _).trans hf) C one
  exact ⟨V,opened,inside,locality,left.increase cap,right.increase cap⟩

#print axioms history_measured_velocity

end CriticalEmbedding.Feedback.PhysicalBand
