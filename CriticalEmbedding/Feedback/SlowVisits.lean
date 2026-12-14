import CriticalEmbedding.Feedback.SlotPayments

/-! Combine the actual slow representatives before estimating the
velocity. A late visit is charged at its own price, including the
common spectral loss. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section EnvelopeComparison
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}


variable {ℓ J k : ℕ}

def revisitBill (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin (ℓ+1) → ℝ) (h initial : ℝ) : Fin (ℓ+1) → ℝ :=
  let vals := registeredFineValues fee h par.η (7*(blockExponent k/5120)) initial
  fun p => solution p*h^(-par.η)*vals p.val

def revisitBase (par : PhysicalFeedbackParameters n k)
    (fee solution : Fin (ℓ+1) → ℝ) (initial P : ℝ) : ℝ :=
  let vals := registeredFineValues fee 1 par.η (7*(blockExponent k/5120)) initial
  P*∑ p, solution p*vals p.val

theorem revisit_tail_at (G : ℕ → M → Y) (y : M)
    (d : Pos) {b P : ℝ} (np : 0 ≤ P)
    (bill : Fin (ℓ+1) → ℝ) (tail : (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤ b)
    (prices : ∀ p : Fin (ℓ+1), ‖G p.val y‖ ≤ (d:ℝ)^2*(2*(P*bill p))) :
    ‖(∑ i ∈ Finset.range (ℓ+1), G i) y - G 0 y‖ ≤ (d:ℝ)^2*(2*(P*b)) := by
  rw [← Pi.sub_apply,visit_difference_range,Finset.sum_apply]
  apply le_trans (norm_sum_le _ _)
  refine le_trans (Finset.sum_le_sum (fun i _ => prices i)) ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail np) (by norm_num)) (sq_nonneg _)

#print axioms revisit_tail_at


theorem slow_visits (par : PhysicalFeedbackParameters n k)
    (smallAngle : par.η < blockExponent k/400000)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (e : OpenPartialHomeomorph M X) (F H : ℕ → M → Y)
    (d : Pos) (c : X) (ξ : StrongDual ℝ X)
    {O : Set X} (op : IsOpen O) :
    let bill := revisitBill par fee solution h initial
    let base := revisitBase par fee solution initial P
    let U := ∑ i ∈ Finset.range (ℓ+1), F i
    let V := ∑ i ∈ Finset.range (ℓ+1), H i
    (∀ i : Fin (ℓ+1), SlowPair J d c ξ O (F i.val ∘ (e.symm : X → M))
        (H i.val ∘ (e.symm : X → M)) (P*bill i)) →
    0 ≤ base ∧ SlowPair J d c ξ O (U ∘ (e.symm : X → M))
      (V ∘ (e.symm : X → M)) (base*h^(-par.η)) ∧
    ∀ x ∈ O, ‖U (e.symm x) - F 0 (e.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent k/1024)) ∧
      ‖V (e.symm x) - H 0 (e.symm x)‖ ≤ (d:ℝ)^2*(2*base*h^(blockExponent k/1024)) := by
  intro bill base U V paid
  obtain ⟨_,bn,all,tail⟩ := registered_fine_tail_sharp par smallAngle fee solution nf ns
    h initial hp unit start
  refine ⟨mul_nonneg np bn,?_,?_⟩
  · have total := registered_fine_slow_sum (J:=J+1) e F H d (doubleVisitPhase d c ξ)
      bill P op (fun i => by
        dsimp only
        rw [mul_comm P ((d:ℝ)^2),mul_assoc]
        exact paid i)
    have use : SlowPair J d c ξ O (U ∘ (e.symm : X → M)) (V ∘ (e.symm : X → M))
        (P*∑ i, bill i) := total.2
    apply use.increase
    unfold base revisitBase
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left all np
  · intro x hx
    let g := h^(blockExponent k/1024)
    have a := revisit_tail_at F (e.symm x) d np bill tail (fun i => ((paid i).positions hx).1)
    have b := revisit_tail_at H (e.symm x) d np bill tail (fun i => ((paid i).positions hx).2)
    rw [mul_assoc 2]
    unfold base revisitBase
    rw [mul_assoc P]
    exact ⟨a,b⟩

#print axioms slow_visits

end EnvelopeComparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
