import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Feedback.SlowRepresentatives

/-! An arbitrary number of visits, summed at their own width. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

/-- Reuse the actual two envelopes, on the same open set, with one
common price for all orders. The constant multiplying the single
spectral loss is independent of the amplitude and the carrier sample. -/
theorem registered_fine_slow_velocity_sharp
    {J ℓ k : ℕ} (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) (P freq : ℝ) (np : 0 ≤ P) :
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ p : Fin (ℓ+1), solution p*unit p.val
    let K := (1+(2:ℝ)^J*(2*freq))*(P*base)
    ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
      ∀ (U V : ℕ → M → Y) (d₀ : Pos), (d₀:ℝ) ≤ 1 →
      ∀ (c : X) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ freq →
      ∀ {O : Set X}, IsOpen O → O ⊆ e.target →
      let vals := registeredFineValues fee h par.η gain initial
      let φ := fun _ : Unit => fun x => ξ (x-c)
      let wave := fun _ : Unit => (d₀:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
      (∀ i : Fin (ℓ+1),
        let price := P*(d₀:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
        ∃ re im : X → Y, ForcingJet J d₀ O O re price ∧ ForcingJet J d₀ O O im price ∧
          ∀ x ∈ O,
            U i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
            V i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
      let price := K*h^(-par.η)
      0 ≤ K ∧ 0 ≤ price ∧
        ∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
          W.realField i = (∑ p ∈ Finset.range (ℓ+1), U p) →
          W.imagField i = (∑ p ∈ Finset.range (ℓ+1), V p) →
          ∀ {B : Set X}, IsOpen B → B ⊆ O → EqOn (tab.phase i) carrier B →
          ∀ l : ℕ, l+1 ≤ J →
            ForcingJet l d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) price ∧
            ForcingJet l d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) price := by
  intro gain unit base K h hp small e chart U V d₀ short c ξ hf O op target vals φ wave carrier jets price
  let A := 1+(2:ℝ)^J*(2*freq)
  have ng := (norm_nonneg ξ).trans hf
  have na : 0 ≤ A := by unfold A; positivity
  let bill := fun i => solution i*h^(-par.η)*vals i.val
  let speed := P*∑ i, bill i
  obtain ⟨nn,re,im,left,right,rotate⟩ :=
    registered_fine_slow_sum (J:=J) e U V d₀ carrier bill P op jets
  obtain ⟨_,nb,total⟩ := registered_fine_values_sharp par fee solution nf ns h initial hp small start
  have nk : 0 ≤ K := mul_nonneg na (mul_nonneg np nb)
  have pay : A*speed ≤ price := by
    change A*(P*∑ i, bill i) ≤ A*(P*base)*h^(-par.η)
    rw [mul_assoc A,mul_assoc P]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total np) na
  refine ⟨nk,mul_nonneg nk (Real.rpow_nonneg hp.le _),?_⟩
  intro W tab i r s B opened sub phase l order
  have lower {f : X → Y} (jet : ForcingJet J d₀ O O f ((d₀:ℝ)^2*speed)) :
      ForcingJet (l+1) d₀ B B f ((d₀:ℝ)^2*speed) :=
    ⟨jet.smooth.mono sub,(jet.smooth.mono sub).of_le (by simp),jet.budget.2.1,
      fun j hj x hx => jet.budget.2.2 j (hj.trans order) x (sub hx)⟩
  have row := registered_fine_slow_table tab e chart i c d₀ ξ hf nn short opened (sub.trans target)
    re im (lower left) (lower right) phase (by rw [r,s]; exact fun x hx => rotate x (sub hx))
  have enough : (1+(2:ℝ)^l*(2*freq))*speed ≤ A*speed :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        ((Nat.le_succ _).trans order)) (by positivity))) nn
  exact ⟨row.1.increase (enough.trans pay),row.2.increase (enough.trans pay)⟩

#print axioms registered_fine_slow_velocity_sharp

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
