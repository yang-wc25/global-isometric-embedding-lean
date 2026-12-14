import CriticalEmbedding.Feedback.PhysicalTableDemand
import CriticalEmbedding.Feedback.PhysicalInstalledGrades

/-! A single retained correction observation pays the spatial rule, the
entire Hermite profile, and the later three source orders. The original
observation is kept at Q, so the initial fee still uses this order. -/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper
open scoped ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Convergence.Smoothing Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n stage : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] {atlas : BufferedScalarAtlas idx n M} {block : TransferBlock}

/-- The input block and native chart are unchanged at all these orders. -/
theorem physical_table_observation
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (m overhead material : ℕ)
    (paid : overhead + physicalTableRequest request par m ≤ material)
    (source : CorrectionSourceObservation atlas block (max m (max 1 material+514))) :
    let depth := (refinement_depth stage).choose
    let span := nativeGridFeedbackDepth n stage
    let N := quarticFeedbackBase m span (0 : Fin 2).castSucc
    let full := quarticFeedbackOrder m span
    let moment := (stencil_order par (refinement_depth stage).choose_spec.1).choose
    let grade := selectedMaterialGrade request par N moment (fun _ : Fin depth => moment)
    let Q := max m (max 1 material+514)
    grade 0 + 1 ≤ material ∧ full+2+514 ≤ Q ∧
    (∀ i : Fin 3, ∀ j ≤ quarticFeedbackSourceOrder m span i+2+514,
      CorrectionSourceObservation atlas block j) ∧
    ∀ t : Fin depth,
      let J := grade t.succ
      let shape := max (J+moment+n+1) (N+3) + moment
      let profile := historyProfileOrder request (historyProfileMoments par) (8*(J+1)+1)
      let need := profile (2*span+1+1+1)
      (∀ j ≤ shape+1+514, CorrectionSourceObservation atlas block j) ∧
      (∀ j ≤ need+1+514, CorrectionSourceObservation atlas block j) ∧
      ∀ p : ℕ,
        let order := profile (2*span+1+1-p)
        4*(full+1)+1 ≤ order ∧ order+1 ≤ material ∧
        ∀ j ≤ order+1+514, CorrectionSourceObservation atlas block j := by
  intro depth span N full moment grade Q
  have bounds := (physical_table_orders request par m).2.2 overhead material paid
  have first : grade 0 + 1 ≤ material := bounds.2.1
  have same (W : ℕ) (fit : W ≤ material) : W+514 ≤ Q :=
    (Nat.add_le_add_right (fit.trans (le_max_right 1 material)) 514).trans (le_max_right _ _)
  have lower (j : ℕ) (h : j ≤ Q) : CorrectionSourceObservation atlas block j :=
    fun c s hs i z hz => (source c s hs i z hz).lower_grade h
  refine ⟨first,same _ bounds.2.2.2.1,?_,?_⟩
  · intro i j h
    exact lower j (h.trans (same _ (bounds.2.2.2.2.1 i)))
  intro t J shape profile need
  have simultaneous := installed_material_observation (levels:=depth)
    request par N moment material m first source t
  refine ⟨simultaneous.2,simultaneous.1,?_⟩
  intro p order
  have schedule := bounds.2.2.2.2.2 t p
  exact ⟨schedule.2.1,schedule.2.2,fun j hj => lower j (hj.trans (same _ schedule.2.2))⟩

#print axioms physical_table_observation
end CriticalEmbedding.Feedback.PhysicalBand
