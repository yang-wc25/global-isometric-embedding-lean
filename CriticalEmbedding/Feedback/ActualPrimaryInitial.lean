import CriticalEmbedding.Feedback.ActualPrimaryInitialRecursion
import CriticalEmbedding.Feedback.ActualPrimaryOrderPrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The source is fixed before choosing a Hermite request table. Its
original receipt, higher-order paths and every funded initial reading
refer to this single Schwartz function. -/
abbrev RegisteredActualInitialKernelSource (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (bill paletteCompare coefficient : ℝ) (schedule length dim : ℕ) (power : Pos)
    (target material degree : ℕ) : Prop :=
    ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
      RegisteredActualFullIteratedKernelReceipt site par o P W src other wave slot mask θ anchor
        rate J N J₀ B I c d A floor cap ε lower upper j center t bill
        (schedule+registeredFineMoments par-1) seed ∧
      ∀ ids : ℕ → ℕ → Finset (ℕ × ℕ),
        RegisteredHermiteBudget ids 7 schedule length par dim power target material degree →
        RegisteredActualInitialSeedPrice site par o P anchor bill
          (schedule+registeredFineMoments par-1) N B I c d paletteCompare coefficient ids schedule length seed

/-- Use the same seed of the higher-order paths for each already paid
request table. No choice of source depends on the requested rectangle. -/
theorem registered_actual_initial_kernel_source (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask θ : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (floor cap ε : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap)
    (j : Fin P.count) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (bill paletteCompare coefficient : ℝ) (schedule length dim : ℕ) (power : Pos)
    (target material degree : ℕ)
    (full : RegisteredActualFullIteratedKernelSource site par o P W src other wave slot mask θ anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t bill
      (schedule+registeredFineMoments par-1))
    (tensor : N₁.stress = registeredMaterialTensor n)
    {x : ℝ} (width : (d:ℝ) = Real.sqrt (site.amplitude^x))
    (moment : RegisteredActualSlotMomentBound site par paletteCompare x c (site.chart o anchor))
    (scale : bill = coefficient*site.amplitude^(-par.η)) :
    RegisteredActualInitialKernelSource site par o P W src other wave slot mask θ anchor
      rate J N J₀ B I c d A floor cap ε lower upper j center t bill paletteCompare coefficient
      schedule length dim power target material degree := by
  obtain ⟨seed,receipt⟩ := full
  refine ⟨seed,receipt,?_⟩
  intro ids paid
  exact registered_actual_initial_seed_price site par o P anchor bill N B I c d paletteCompare
    coefficient ids schedule length seed paid tensor width moment scale receipt.2.1

#print axioms registered_actual_initial_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
