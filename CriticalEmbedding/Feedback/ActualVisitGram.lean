import CriticalEmbedding.Feedback.VisitColumn
import CriticalEmbedding.Feedback.ActualClockPrices
import CriticalEmbedding.Feedback.ActualBilledLattice
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section RegisteredVisitGram
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- On the actual table compare the sum with its own first visit.
The terms of U and V are the representatives retained by positions37.
The same scalar is used on each whole real and imaginary field. -/
theorem registered_visit_actual_gram {L₀ J m : ℕ}
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (d : Pos) (U V : ℕ → M → Y) (bill : Fin (L₀+1) → ℝ)
    (price amp err : ℝ) (np : 0 ≤ price)
    (positions : ∀ p : Fin (L₀+1),
      let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
      let amount := price*(bill p/(d:ℝ))
      ForcingJet J ell ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
      ForcingJet J ell ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount)
    (bought : (d:ℝ)*bill 0 + (∑ p : Fin (L₀+1) with 0 < p.val, bill p) ≤ (d:ℝ)^3*err)
    (order : m+1 ≤ J) (w : Pos) (narrow : (w:ℝ) ≤ (d:ℝ)^2) :
    let b := |amp|*price*(bill 0/(d:ℝ)^3)
    let r := |amp|*price*err
    let full := fun A : ℕ → M → Y => amp • (∑ i ∈ Finset.range (L₀+1), A i)
    let first := fun A : ℕ → M → Y => amp • (A 0)
    RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob (full U) (full V) -
        registeredVisitVelocity ob (first U) (first V)) r ∧
    ForcingJet m w ob.target ob.target
      (chartTensorField ob (physicalHermitianMeanTensor (full U) (full V)).val -
        chartTensorField ob (physicalHermitianMeanTensor (first U) (first V)).val)
      (2^m*((2*b+r)*r)) := by
  intro b r full first
  let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
  let I := (Finset.range (L₀+1)).erase 0
  let T := ∑ p : Fin (L₀+1) with 0 < p.val, bill p
  have initial := positions 0
  have left (A : ℕ → M → Y)
      (a : ForcingJet J ell ob.target ob.target (A 0 ∘ (ob.symm : X → M))
        (price*(bill 0/(d:ℝ)))) :
      ForcingJet J ell ob.target ob.target (first A ∘ (ob.symm : X → M)) ((ell:ℝ)*b) := by
    have eq : (ell:ℝ)*b = |amp|*(price*(bill 0/(d:ℝ))) := by
      change (d:ℝ)^2*(|amp|*price*(bill 0/(d:ℝ)^3)) = _
      field_simp [d.property.ne'] <;> ring
    rw [eq]
    exact ForcingJet.scale ob.open_target Subset.rfl amp a
  have head : 0 ≤ price*((d:ℝ)*bill 0) := by
    have eq : price*((d:ℝ)*bill 0) = (d:ℝ)^2*(price*(bill 0/(d:ℝ))) := by
      field_simp [d.property.ne'] <;> ring
    rw [eq]
    exact mul_nonneg (sq_nonneg _) initial.1.budget.2.1
  have paid : price*T ≤ price*((d:ℝ)^3*err) := by
    have cap := mul_le_mul_of_nonneg_left bought np
    rw [mul_add] at cap
    exact (le_add_of_nonneg_left head).trans cap
  have fit : |amp|*(price*(T/(d:ℝ))) ≤ (ell:ℝ)*r := by
    calc
      _ = |amp|*(price*T/(d:ℝ)) := by rw [mul_div_assoc]
      _ ≤ |amp|*(price*((d:ℝ)^3*err)/(d:ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right paid d.property.le) (abs_nonneg _)
      _ = _ := by
        change _ = (d:ℝ)^2*(|amp|*price*err)
        field_simp [d.property.ne'] <;> ring
  have later := registered_visit_later_positions ob d U V bill J price positions amp
  have right (A : ℕ → M → Y)
      (a : ForcingJet J ell ob.target ob.target
        (fun x => amp • (∑ i ∈ I, A i (ob.symm x))) (|amp|*(price*(T/(d:ℝ))))) :
      ForcingJet J ell ob.target ob.target ((full A - first A) ∘ (ob.symm : X → M))
        ((ell:ℝ)*r) := by
    refine ForcingJet.congr ob.open_target Subset.rfl (a.increase fit) ?_
    intro x _
    have eq := Finset.add_sum_erase (Finset.range (L₀+1)) (fun i => A i (ob.symm x))
      (Finset.mem_range.mpr (Nat.succ_pos L₀))
    change amp • ((∑ i ∈ Finset.range (L₀+1), A i) (ob.symm x)) - amp • (A 0 (ob.symm x)) = _
    rw [Finset.sum_apply,← eq,smul_add,add_sub_cancel_left] <;> rfl
  exact registered_visit_gram_of_positions ob hob (full U) (full V) (first U) (first V)
    (ell:=ell) (w:=w) (b:=b) (r:=r) order narrow
    ⟨left U initial.1,left V initial.2⟩ ⟨right U later.1,right V later.2.1⟩

#print axioms registered_visit_actual_gram

end RegisteredVisitGram
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
