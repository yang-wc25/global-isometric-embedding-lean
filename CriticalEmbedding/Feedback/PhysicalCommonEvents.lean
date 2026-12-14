import CriticalEmbedding.Feedback.PhysicalAngleMarginal

/-! The mixed draw uses the original product laws. A single upper bound
for the one-letter events can be fixed before the actual sheet count,
source arities, amplitude, location and frequency are known. -/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Topology Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

theorem common_sheet_read {s : ℕ} (a : Fin s → ℕ) (j : Fin s) :
    let read : ((i : Fin s) → Y (a i)) →L[ℝ] Y (a j) := ContinuousLinearMap.proj j
    ‖read‖ ≤ 1 ∧ ∀ θ : Set.univ.pi (fun i => K (a i)),
      read θ.val = (sheetRead (fun i => K (a i)) j θ).val := by
  intro read
  refine ⟨?_,fun _ => rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_le_pi_norm x j

#print axioms common_sheet_read

theorem ordinary_layout_budget (count arityCap : ℕ) (fee r : ℝ) :
    ∃ ordinary : ℝ≥0, ∀ s ≤ count, ∀ a : Fin s → ℕ, (∀ i, a i ≤ arityCap) →
      (∀ i, IsCompact (K (a i))) →
      let B := Set.univ.pi fun i => K (a i)
      let law := compactMaterialHaar B (Measure.pi fun i => μ (a i))
      ∀ (j : Fin s) (β η h : ℝ), 0 < h → ∀ Φ : K (a j) → ℝ,
        (compactMaterialHaar (K (a j)) (μ (a j))).real (spectralFailure Φ (h^η)) ≤
          fee*h^η/(r*h^β) →
        law.real (spectralFailure (Φ ∘ sheetRead (fun i => K (a i)) j) (h^η)) ≤
          (ordinary:ℝ)*h^(η-β) := by
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (arityCap+1)
  let shape := fun l : Layout => fun i : Fin l.1.val => (l.2 i).val
  let rate := fun (l : Layout) (j : Fin l.1.val) =>
    (complementMass (fun i => μ (shape l i)) (fun i => K (shape l i)) j).toReal * (fee/r)
  let total := fun l : Layout => ∑ j, |rate l j|
  have nn (l : Layout) : 0 ≤ total l := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨⟨∑ l, total l,Finset.sum_nonneg (fun l _ => nn l)⟩,?_⟩
  intro s hs a ha compact B law j β η h hp Φ paid
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩⟩
  have first : |rate l j| ≤ total l :=
    Finset.single_le_sum (f:=fun k => |rate l k|) (fun k _ => abs_nonneg (rate l k)) (Finset.mem_univ j)
  have cap : total l ≤ ∑ z, total z :=
    Finset.single_le_sum (fun z _ => nn z) (Finset.mem_univ l)
  have bound := ordinary_sheet_charge (fun i => μ (a i)) (fun i => K (a i))
    compact j (β:=β) (η:=η) (r:=r) (fee:=fee) hp Φ paid
  exact bound.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self (rate l j)).trans (first.trans cap)) (Real.rpow_nonneg hp.le _))

#print axioms ordinary_layout_budget
end CriticalEmbedding.Endpoint.PhysicalAngles
