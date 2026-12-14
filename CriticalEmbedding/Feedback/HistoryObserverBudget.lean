import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-! # The two observer budgets on one measured row

Pay the derivative of order one and the positive order table separately.
Use the actual spectral kernel rate. The table below is chosen before
any sampled room, and covers every geometry on its own original domain.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff NNReal
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q

theorem history_observer_budget (basis : Module.Basis (Fin n) ℝ F) (N : ℕ)
    (α : ℝ) (ap : 0 < α) (T K value inv framePrice : ℝ)
    (price : ℝ≥0) (cost : ℕ → ℝ) :
    ∃ rates : MixedInverseRates, ∃ kernel : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis rates = rates ∧
    (price:ℝ)*T ≤ rates.phase ∧ (price:ℝ)*T^2 ≤ kernel.hessian ∧
    (price:ℝ)*T^(N+1) ≤ rates.phaseJet ∧ 4*K+1 ≤ kernel.angles ∧
    cost 1 ≤ kernel.rowSlope ∧
    ∀ (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (slope : ℝ) (G : X → Y)
      (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (O Z : Set X)
      (ell δ : ℝ), 0 ≤ δ →
    PhysicalSourceRowGeometry tensor slope G frame strength O Z ell (δ/2) N
      (α^2) value (cost N) inv framePrice 1 →
    PhysicalSourceRowGeometry tensor slope G frame strength O Z ell (δ/2) N
      rates.immersion rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse
      rates.frame rates.strength := by
  let rates : MixedInverseRates := {
    phase := Real.toNNReal ((price:ℝ)*T)
    phaseJet := Real.toNNReal ((price:ℝ)*T^(N+1))
    shapeJet := Real.toNNReal (cost N/2)
    kernel := 0
    rightInverse := Real.toNNReal inv
    frame := Real.toNNReal framePrice
    strength := Real.toNNReal 1
    immersion := ⟨α^2,sq_pos_of_pos ap⟩
    position := Real.toNNReal value }
  let kernel : MaterialGridKernelCosts := {
    angles := Real.toNNReal (4*K+1)
    rowSlope := Real.toNNReal (cost 1)
    hessian := Real.toNNReal ((price:ℝ)*T^2) }
  refine ⟨MaterialGridKernelCosts.rates basis rates,kernel,rfl,Real.le_coe_toNNReal _,
    Real.le_coe_toNNReal _,Real.le_coe_toNNReal _,Real.le_coe_toNNReal _,
    Real.le_coe_toNNReal _,?_⟩
  intro tensor slope G frame strength O Z ell δ nn geo
  have paid : cost N ≤ 2*(rates.shapeJet:ℝ) := by
    have half : cost N/2 ≤ (rates.shapeJet:ℝ) := Real.le_coe_toNNReal _
    linarith only [half]
  exact { geo with
    position := fun i hi z hz => (geo.position i hi z hz).trans (Real.le_coe_toNNReal _)
    rows := fun i low hi z hz => (geo.rows i low hi z hz).trans
      (mul_le_mul_of_nonneg_right paid (div_nonneg nn (by norm_num)))
    inverse := fun z hz => (geo.inverse z hz).trans (Real.le_coe_toNNReal _)
    frameJets := fun i hi z hz =>
      ⟨(geo.frameJets i hi z hz).1.trans (Real.le_coe_toNNReal _),
        (geo.frameJets i hi z hz).2.trans (Real.le_coe_toNNReal _)⟩ }

#print axioms history_observer_budget

end CriticalEmbedding.Feedback.PhysicalBand
