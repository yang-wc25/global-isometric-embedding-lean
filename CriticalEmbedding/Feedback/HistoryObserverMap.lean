import CriticalEmbedding.Feedback.InstalledColumn

/-! # The actual correction controls every receiving ball

Only the retained incoming exponent is used from the previous
standard class. The scale of the correction itself stays fixed.
The square root of the fine reference is admissible at the entire
purchased map order, independently of all letter choices.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Installation Endpoint CriticalEmbedding.Phase1
variable {n stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype L] [DecidableEq L] [T2Space M]
  [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)

theorem history_observer_map (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (centers : L → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F₀ : M → Y) (sm : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F₀)
    (μ price α ρ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (p : PhysicalIterationState (n:=n) (M:=M)) (par : PhysicalFeedbackParameters n stage)
    (phase : L → Reg → X → ℝ) (tune : L → Reg → ℝ) (Q : ℕ)
    (source : PhysicalCorrectionOrderAt atlas centers scale blocks g F₀ μ price α ρ stage Q p)
    (inc : p.incomingExponent ≤ blockExponent stage*((64/129)*(1+1/4096)))
    (eps : (blocks stage).ε = blockExponent stage/2048) :
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F₀ sm μ positive unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let ell := Real.sqrt (site.amplitude^(blockExponent stage+2*par.β))
    0 < ell ∧ ell ≤ p.width*p.amplitude^(blocks stage).ε ∧
    ∀ i : L,
    let G := site.G ∘ ((site.chart i).symm : X → M)
    (∀ z ∈ site.obs i, ∀ w : X, α^2*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) ∧
    (∀ j ≤ Q, ∀ z ∈ site.obs i, ell^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ max price 1) := by
  intro site ell
  have ep : 0 < ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)
  have fit : ell ≤ p.width*p.amplitude^(blocks stage).ε := by
    change Real.sqrt (p.amplitude^(blockExponent stage+2*par.β)) ≤
      p.amplitude^p.incomingExponent*p.amplitude^(blocks stage).ε
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul p.positive.le,←Real.rpow_add p.positive,eps]
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    linarith only [inc,blockExponent_pos stage,par.beta_pos]
  refine ⟨ep,fit,?_⟩
  intro i G
  have measured := source.carrier_map_prices hs floor i (site.obs i) (site.obs i)
    Subset.rfl Subset.rfl ell ep.le fit
  exact measured.2.2

#print axioms history_observer_map

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
