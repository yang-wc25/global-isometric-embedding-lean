import CriticalEmbedding.Feedback.RegisteredTickets

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

/-- Two atoms at the same angle can have different positive masses. A point
in either component of the first slot still belongs to the second slot. -/
theorem registered_actual_slot_support {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (P : GlobalSamplingPrimary Θ n M)
    (t j : Fin Q.count) (same : Q.point t = Q.point j) :
    tsupport ((Q.positions P).realPosition t) ∪ tsupport ((Q.positions P).imagPosition t) ⊆
      tsupport ((Q.positions P).realPosition j) ∪ tsupport ((Q.positions P).imagPosition j) := by
  have posj : Real.sqrt (Q.weight j) ≠ 0 := (Real.sqrt_pos.mpr (Q.positive j)).ne'
  have move (f : M → Y) : tsupport (Real.sqrt (Q.weight t) • f) ⊆
      tsupport (Real.sqrt (Q.weight j) • f) := by
    apply closure_mono
    intro x hx
    change Real.sqrt (Q.weight t) • f x ≠ 0 at hx
    change Real.sqrt (Q.weight j) • f x ≠ 0
    refine smul_ne_zero posj (fun zero => hx ?_)
    rw [zero, smul_zero]
  change tsupport (Real.sqrt (Q.weight t) • P.realPosition (Q.point t)) ∪
      tsupport (Real.sqrt (Q.weight t) • P.imagPosition (Q.point t)) ⊆
      tsupport (Real.sqrt (Q.weight j) • P.realPosition (Q.point j)) ∪
      tsupport (Real.sqrt (Q.weight j) • P.imagPosition (Q.point j))
  rw [same]
  exact Set.union_subset_union (move _) (move _)

variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- Recover the very same requested slot in the old lattice, even when the
cell was selected through another atom with the same angular point. -/
theorem registered_actual_slot_occupied [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {Host : L → Type*} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor metric (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms) (order : ℕ) (step v : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M) :
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let number := registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))) (t j : Fin slots),
      (atoms i l).point t = (atoms i l).point j →
      ∀ p s : Fin W.weight.count, p = number ⟨i,index i l,t⟩ → number.symm s = ⟨i,index i l,j⟩ →
        ∀ B : Set M, p ∈ W.occupiedModes B → s ∈ W.occupiedModes B := by
  intro index atoms W number i l t j same p s atSlot node B old
  let lay := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
    Fin 1 × Fin slots
  let reads := fun a : lay =>
    let fields := (atoms a.1.1 a.1.2).positions (fresh a.1.1 a.1.2)
    tsupport (fields.realPosition a.2.2) ∪ tsupport (fields.imagPosition a.2.2)
  have address (m : Fin slots) :
      (Fintype.equivFin lay).symm (number ⟨i,index i l,m⟩) = ⟨⟨i,l⟩,0,m⟩ := by
    change (Fintype.equivFin lay).symm (Fintype.equivFin lay
      ⟨⟨i,Fintype.equivFin (part.chargedGridIndex rooms i step)
        ((Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l)⟩,0,m⟩) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have target : s = number ⟨i,index i l,j⟩ :=
    (number.apply_symm_apply s).symm.trans (congrArg number node)
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp old
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,?_⟩
  change x ∈ reads ((Fintype.equivFin lay).symm p) at active
  change x ∈ reads ((Fintype.equivFin lay).symm s)
  rw [atSlot,address] at active
  rw [target,address]
  exact registered_actual_slot_support (atoms i l) (fresh i l) t j same active

#print axioms registered_actual_slot_support
#print axioms registered_actual_slot_occupied

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
