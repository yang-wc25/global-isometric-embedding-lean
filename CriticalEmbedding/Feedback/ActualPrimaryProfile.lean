import CriticalEmbedding.Feedback.FineStress
import CriticalEmbedding.Feedback.ActualPrimarySeedSolve

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n qFrame : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}

variable {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
  {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S qFrame F₁ chart σ₁}
  {yc : X}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000

/-- A reading on the requested rectangle pays for all four profiles
of that same forced step, with one spectral factor at each order. -/
abbrev MaterialHaarRoom.RegisteredActualProfilePrice
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (h η : ℝ) (cap : ℕ → ℝ) : Prop :=
    ∀ (m : ℕ) (χ : X → ℝ) (y₀ : X) (r : ℝ) (d : Pos)
      (seed dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
      (total drift : ℝ) (basisFee : I → ℝ),
      P.RegisteredActualSeedStepAt j c center t basis ε ids fee χ y₀ r m d
        seed dst A B a b total drift basisFee →
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c center t)
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let slots := registeredFineSlots ids
      let request := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) m
      ∀ value : ℝ, RegisteredActualKernelReading request tests seed value →
        ∀ w ≤ m, RegisteredProfileCosts m w A B a b (cap m*h^(-η)*value)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
