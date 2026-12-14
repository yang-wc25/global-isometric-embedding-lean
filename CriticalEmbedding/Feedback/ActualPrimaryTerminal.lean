import CriticalEmbedding.Feedback.OrdinarySlotError

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

/-- Reassemble the linear functional from its fixed basis readings. -/
private theorem terminal_basis_jet {K I : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] [Fintype I] (basis : Module.Basis I ℝ K)
    (dst : X → K →L[ℝ] ℂ) {J : ℕ} {basisFee : I → ℝ}
    (paid : ∀ i, ForcingJet J ⟨1,zero_lt_one⟩ univ univ (fun y => dst y (basis i)) (basisFee i)) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ K ℂ (basis.coord i).toContinuousLinearMap
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ dst (∑ i, ‖attach i‖ * basisFee i) := by
  intro attach
  let part := fun i => attach i ∘ (fun y => dst y (basis i))
  have total := ForcingJet.sum isOpen_univ (Subset.refl _) Finset.univ part
    (fun i => ‖attach i‖ * basisFee i)
    (fun i _ => ForcingJet.linear isOpen_univ (Subset.refl _) (attach i) (paid i))
  refine ForcingJet.congr isOpen_univ (Subset.refl _) total ?_
  intro y _
  apply ContinuousLinearMap.ext
  intro q
  rw [ContinuousLinearMap.sum_apply]
  have eq := congrArg (dst y) (basis.sum_repr q)
  rw [map_sum] at eq
  simp only [map_smul] at eq
  exact eq.symm

variable {h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
  {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
  {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ₁ : ℝ}
  {N₁ : NormalMeanChart S h F₁ chart σ₁} {yc : CriticalEmbedding.E n}

/-- The actual outgoing source keeps its basis price through order `J`.
The cutoff support gives the global unit jet, and the inverse affine map
transfers this jet to the physical width `d` with the same price. -/
theorem MaterialHaarRoom.registered_actual_primary_terminal
    (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (d : Pos)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) {y₀ : X} {r : ℝ} (held : tsupport χ ⊆ ball y₀ r)
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (dst : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) {J : ℕ} {basisFee : I → ℝ}
    (nextEq : ∀ y q, dst y q = -P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ)
    (jets : ∀ i,
      let O := (fun y : X => c+(d:ℝ) • y) ⁻¹' ball y₀ r
      ForcingJet J ⟨1,zero_lt_one⟩ O O
        (fun y => P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (basisFee i)) :
    let attach := fun i =>
      ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
    let value := ∑ i, ‖attach i‖ * basisFee i
    ForcingJet J ⟨1,zero_lt_one⟩ univ univ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) value ∧
      ForcingJet J d univ univ (fun w => dst ((d:ℝ)⁻¹ • (w-c))) value := by
  intro attach value
  have paid (i : I) : ForcingJet J ⟨1,zero_lt_one⟩ univ univ
      (fun y => dst y (basis i)) (basisFee i) := by
    have globalJet : ForcingJet J ⟨1,zero_lt_one⟩ univ univ
        (fun y => P.ordinaryDoubleKernelRemainder j c y t (basis i) d A B a b χ) (basisFee i) := by
      have bound := registeredKernelBuffer (U:=univ) (w:=⟨1,zero_lt_one⟩) (d:=d)
        P j c t (basis i) A B a b χ isOpen_ball held (jets i)
      simpa only [preimage_univ] using bound
    refine ForcingJet.congr isOpen_univ (Subset.refl _)
      (ForcingJet.neg isOpen_univ (Subset.refl _) globalJet) ?_
    exact fun y _ => nextEq y (basis i)
  have unit := terminal_basis_jet basis (dst : X → (N₁.row c).ker →L[ℝ] ℂ) paid
  exact ⟨unit,registered_fine_terminal_shift unit c d⟩

#print axioms MaterialHaarRoom.registered_actual_primary_terminal

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
