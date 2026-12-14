import CriticalEmbedding.Feedback.PhysicalMaterialGrades
import CriticalEmbedding.Convergence.PhysicalCorrectionSource

/-! Fix the actual joint cubature degree for every width expansion.
The incoming source is purchased at the maximum of the next transfer
grade and the enlarged material order with its original reserve. All
rectangles and offsets use observations of this same block. -/

noncomputable section
open Set Function Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff Classical

namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint.SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
variable {n stage levels : ℕ}

theorem installed_material_grades
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (N grid budget next : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0 + 1 ≤ budget) :
    let degree := fun _ : Fin levels => grid
    let grade := selectedMaterialGrade request par N grid degree
    let Q := max next (max 1 budget + 514)
    let moments := historyProfileMoments par
    let L := 2*nativeGridFeedbackDepth n stage+1
    grade (Fin.last levels) = N ∧ grade 0 ≤ budget ∧ budget ≤ Q ∧
    historyMaterialDepth n grid N (fun t => grade t.succ) degree ≤ budget ∧
    blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ) ∧
    ∀ t : Fin levels,
      let J := grade t.succ
      let m := max (J+grid+n+1) (N+3)
      let base := 8*(J+1)+1
      let need := historyProfileOrder request moments base (L+1+1)
      let profile := fun p => historyProfileOrder request moments base (L+1-p)
      N+3 ≤ grade t.castSucc ∧
      m+grid ≤ grade t.castSucc ∧
      grade t.castSucc+1 ≤ budget ∧
      base+1 ≤ budget ∧
      need+1 ≤ grade t.castSucc ∧
      need+1+514 ≤ Q ∧
      (∀ p, base ≤ profile p ∧ profile p+1 ≤ need) ∧
      (∀ p ≤ grid, ∀ b ≤ J, ∀ j ≤ grid-p,
        b+(grid-p-j+1)+j ≤ m+grid-p) ∧
      (∀ p < L+1,
        (historyProfileRectangle request (profile (p+1))).sup Prod.fst+moments ≤ profile p ∧
        (historyProfileRectangle request (profile (p+1))).sup Prod.snd ≤ profile p) := by
  intro degree grade Q moments L
  have a : grade 0+1 ≤ budget := paid
  have b : grade 0 ≤ budget := (Nat.le_succ _).trans a
  have c : budget ≤ Q :=
    ((le_max_right 1 budget).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _)
  obtain ⟨last,_,_,depth,_,step⟩ := selected_material_orders request par N grid degree 0
  refine ⟨last,b,c,depth.trans b,(history_profile_moments par).2,?_⟩
  intro t J m base need profile
  let extra := fun j => historyLayerOrder n N grid j + Finset.univ.sup degree
  obtain ⟨normal,_,_,_,grades,rectangle,_⟩ :=
    history_profile_schedule request par extra N levels t
  obtain ⟨enough,fit,first,_,_,translate⟩ := step t
  have row : grade t.castSucc+1 ≤ budget := (Nat.succ_le_succ first).trans a
  have paidNeed : need+1 ≤ budget := enough.trans (first.trans b)
  have baseFee : base+1 ≤ need := (Nat.succ_le_succ (grades 0).1).trans (grades 0).2
  refine ⟨normal,fit,row,baseFee.trans ((Nat.le_succ _).trans paidNeed),enough,?_,
    grades,translate,rectangle⟩
  exact (Nat.add_le_add_right (paidNeed.trans (le_max_right 1 budget)) 514).trans
    (le_max_right _ _)

#print axioms installed_material_grades

variable {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

theorem installed_material_observation
    (request : ℕ → Finset (ℕ × ℕ)) (par : PhysicalFeedbackParameters n stage)
    (N grid budget next : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0 + 1 ≤ budget)
    {atlas : CriticalEmbedding.Convergence.Smoothing.BufferedScalarAtlas idx n M} {block : TransferBlock}
    (source : CorrectionSourceObservation atlas block (max next (max 1 budget+514))) :
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    let moments := historyProfileMoments par
    let L := 2*nativeGridFeedbackDepth n stage+1
    ∀ t : Fin levels,
      let J := grade t.succ
      let need := historyProfileOrder request moments (8*(J+1)+1) (L+1+1)
      (∀ j ≤ need+1+514, CorrectionSourceObservation atlas block j) ∧
      (∀ j ≤ max (J+grid+n+1) (N+3)+grid+1+514, CorrectionSourceObservation atlas block j) := by
  intro grade moments L t J need
  obtain ⟨_,_,_,_,_,steps⟩ := installed_material_grades request par N grid budget next paid
  obtain ⟨_,fit,row,_,_,enough,_⟩ := steps t
  have bound : max (J+grid+n+1) (N+3)+grid+1+514 ≤ max next (max 1 budget+514) :=
    (Nat.add_le_add_right (((Nat.succ_le_succ fit).trans row).trans
      (le_max_right 1 budget)) 514).trans (le_max_right _ _)
  exact ⟨fun _ hj c s hs i z hz => (source c s hs i z hz).lower_grade (hj.trans enough),
    fun _ hj c s hs i z hz => (source c s hs i z hz).lower_grade (hj.trans bound)⟩

#print axioms installed_material_observation
end CriticalEmbedding.Feedback.PhysicalBand
