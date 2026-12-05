import CriticalEmbedding.NewBatch09.Normal.CompactChartBuffer
import CriticalEmbedding.NewBatch09.Normal.LiftedPhysicalMetricBudget

/-! Independent checks of actual support, chart-boundary values and the empty buffer. -/

noncomputable section
open Set Function
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

/-- The partial identity on the open half-line has a nonempty support frontier.
The lifted constant map equals zero at the boundary, although its material
value there is one. The physical closure meets the complement of the source. -/
example :
    let a := OpenPartialHomeomorph.ofSet (Ioi (0 : ℝ)) isOpen_Ioi
    let N := fun _ : ℝ => (1 : ℝ)
    let Nphys := a.source.indicator (N ∘ (a : ℝ → ℝ))
    Function.support Nphys = Ioi 0 ∧ 0 ∈ tsupport Nphys ∧
      0 ∉ a.source ∧ Nphys (a.symm 0) ≠ N 0 := by
  let lifted := (Ioi (0 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ))
  change Function.support lifted = Ioi 0 ∧ 0 ∈ tsupport lifted ∧
    0 ∉ Ioi (0 : ℝ) ∧ lifted 0 ≠ 1
  have hs : Function.support lifted = Ioi 0 := by
    ext x
    change (Ioi (0 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) x ≠ 0 ↔ x ∈ Ioi 0
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx]
      exact iff_of_true one_ne_zero hx
    · rw [Set.indicator_of_notMem hx]
      exact iff_of_false (by simp) hx
  have hboundary : (0 : ℝ) ∉ Ioi 0 := by simp
  have hzero : lifted 0 = 0 := Set.indicator_of_notMem hboundary _
  have hclosed : tsupport lifted = Ici 0 :=
    (congrArg (fun s : Set ℝ => closure s) hs).trans (closure_Ioi 0)
  exact ⟨hs, hclosed.symm ▸ (show (0 : ℝ) ∈ Ici 0 from Set.self_mem_Ici),
    hboundary, fun h => zero_ne_one (hzero.symm.trans h)⟩

/-- The compact-buffer producer also covers the empty observation set for
an arbitrary partial chart. Compactness of either whole space is unnecessary. -/
example {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
    (a : OpenPartialHomeomorph M X) :
    IsCompact (a.symm '' (∅ : Set X)) ∧ closure (a.symm '' (∅ : Set X)) ⊆ a.source :=
  chartSourceBuffer_of_compact a isCompact_empty (empty_subset _)

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @chartSourceIndicator_support_and_germs
#check @chartSourceIndicator_contMDiff_of_support_buffer
#check @chartSourceBuffer_of_compact
#check @chartSourceIndicator_originalMetricChange_weightedJetBound

#print axioms _root_.contMDiff_of_tsupport
#print axioms _root_.contMDiffAt_of_mem_maximalAtlas
#print axioms _root_.IsCompact.image_of_continuousOn
#print axioms chartHistoryChange_weightedJetBound_of_cutoffMetric
#print axioms chartSourceIndicator_support_and_germs
#print axioms chartSourceIndicator_contMDiff_of_support_buffer
#print axioms chartSourceBuffer_of_compact
#print axioms chartSourceIndicator_originalMetricChange_weightedJetBound

end CriticalEmbedding.NewBatch09
