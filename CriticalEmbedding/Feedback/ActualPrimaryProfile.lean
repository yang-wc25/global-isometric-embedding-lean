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
local notation "Pos" => {t : ℝ // 0 < t}

variable {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S qFrame F₁ chart σ₁} {yc : CriticalEmbedding.E n}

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

/-- The outgoing basis prices at one edge pay for the next edge's
two complex profiles and both real sections on the same finite path. -/
abbrev MaterialHaarRoom.RegisteredActualAdjacentProfilePrice
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (h η : ℝ) (cap : ℕ → ℝ) : Prop :=
    ∀ {depth : ℕ} (gate : ℕ → X → ℝ) (y₀ : X) (r : ℝ) (order : Fin depth → ℕ) (d : Pos)
      (src : Fin (depth+1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
      (A B : Fin depth → SchwartzMap X ℂ) (a b : Fin depth → SchwartzMap X (StrongDual ℝ X))
      (total drift : Fin depth → ℝ) (basisFee : Fin depth → I → ℝ),
      (∀ i : Fin depth,
        P.RegisteredActualSeedStepAt j c center t basis ε ids fee (gate i.val) y₀ r (order i) d
          (src i.castSucc) (src i.succ) (A i) (B i) (a i) (b i) (total i) (drift i) (basisFee i)) →
      let field := P.original j
      let addr := (c,field.offset c + P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c center t)
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
      let slots := registeredFineSlots ids
      let R := max 1 ((r+dist y₀ c)/(d:ℝ))
      let attach := fun k =>
        ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord k).toContinuousLinearMap
      ∀ i next : Fin depth, i.succ = next.castSucc →
        let request := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) (order next)
        request.sup Prod.snd ≤ order i →
        let value := ∑ k, ‖attach k‖ * (R^(request.sup Prod.fst) * basisFee i k)
        RegisteredActualKernelReading request tests (src next.castSucc) value ∧
        ∀ w ≤ order next, RegisteredProfileCosts (order next) w (A next) (B next) (a next) (b next)
          (cap (order next)*h^(-η)*value)

/-- Read the actual successor input using the preceding step's remainder
bound, then apply the single-step estimate at the successor's order. -/
theorem MaterialHaarRoom.RegisteredActualProfilePrice.adjacent
    {P : MaterialHaarRoom law body N₁ yc}
    {j : Fin P.count} {c : X} {center : c ∈ P.window} {t : body (P.sheet j) (P.arity j)}
    {I : Type*} [Fintype I] {basis : Module.Basis I ℝ (N₁.row c).ker}
    {ε : ℝ} {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {fee : ℕ → ℕ → ℝ}
    {h η : ℝ} {cap : ℕ → ℝ}
    (profiles : P.RegisteredActualProfilePrice j c center t basis ε ids fee h η cap) :
    P.RegisteredActualAdjacentProfilePrice j c center t basis ε ids fee h η cap := by
  intro depth gate y₀ r order d src A B a b total drift basisFee steps
    field addr physical tests slots R attach i next adjacent request fit value
  have read : RegisteredActualKernelReading request tests (src next.castSucc) value := by
    rw [← adjacent]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,readings,_⟩ := steps i
    exact readings request fit
  exact ⟨read,profiles (order next) (gate next.val) y₀ r d (src next.castSucc) (src next.succ)
    (A next) (B next) (a next) (b next) (total next) (drift next) (basisFee next)
    (steps next) value read⟩

#print axioms MaterialHaarRoom.RegisteredActualProfilePrice.adjacent

/-- Keep the original single-step purchase and its adjacent-edge
consumer together, without choosing another state or inverse. -/
abbrev MaterialHaarRoom.RegisteredActualProfilePrices
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (center : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (ε : ℝ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ)
    (h η : ℝ) (cap : ℕ → ℝ) : Prop :=
    P.RegisteredActualProfilePrice j c center t basis ε ids fee h η cap ∧
      P.RegisteredActualAdjacentProfilePrice j c center t basis ε ids fee h η cap

theorem MaterialHaarRoom.RegisteredActualProfilePrice.with_adjacent
    {P : MaterialHaarRoom law body N₁ yc}
    {j : Fin P.count} {c : X} {center : c ∈ P.window} {t : body (P.sheet j) (P.arity j)}
    {I : Type*} [Fintype I] {basis : Module.Basis I ℝ (N₁.row c).ker}
    {ε : ℝ} {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {fee : ℕ → ℕ → ℝ}
    {h η : ℝ} {cap : ℕ → ℝ}
    (profiles : P.RegisteredActualProfilePrice j c center t basis ε ids fee h η cap) :
    P.RegisteredActualProfilePrices j c center t basis ε ids fee h η cap :=
  ⟨profiles,MaterialHaarRoom.RegisteredActualProfilePrice.adjacent profiles⟩

#print axioms MaterialHaarRoom.RegisteredActualProfilePrice.with_adjacent

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
