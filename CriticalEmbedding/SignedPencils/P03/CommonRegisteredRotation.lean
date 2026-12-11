import CriticalEmbedding.SignedPencils.P03.OriginalSprayRegisteredScale

/-! # Full measure for the same rotation on a finite material atlas

The parameter and its Euclidean measure stay fixed when the material
source, its held frame, the kernel pivot, or the local coordinates change.
The scale is fixed before taking the finite intersection.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter MeasureTheory Metric GlobalEmbedding.Paper
open scoped MeasureTheory Classical
open CriticalEmbedding.Incidence

private theorem finite_positive_lower_pair {I : Type*} [Fintype I] (r δ : I → ℝ)
    (hr : ∀ i, 0<r i) (hδ : ∀ i, 0<δ i) : ∃ η>0, ∀ i, η≤r i ∧ η≤δ i := by
  classical
  have hs (S : Finset I) : ∃ η>0, ∀ i∈S, η≤r i ∧ η≤δ i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨η,hη,hsmall⟩ := ih
      refine ⟨min η (min (r i) (δ i)),lt_min hη (lt_min (hr i) (hδ i)),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
      · exact ⟨(min_le_left _ _).trans (hsmall j hj).1,(min_le_left _ _).trans (hsmall j hj).2⟩
  obtain ⟨η,hη,hsmall⟩ := hs Finset.univ
  exact ⟨η,hη,fun i => hsmall i (Finset.mem_univ i)⟩

/-- The shared Euclidean rotation has the full-measure property on a
single closed ball at each previously fixed positive scale. Each chart
can have its own radius and its own scale range. -/
theorem finite_registered_raw_full_measure {I : Type*} [Fintype I] {p : ℕ}
    (good : I → ℝ → RealChartSpace p → Prop)
    (hlocal : ∀ i, ∃ r>0, ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : RealChartSpace p, u∈closedBall (0 : RealChartSpace p) r → good i t u) :
    ∃ η>0, ∀ t : ℝ, 0<t → t<η →
      ∀ᵐ u : RealChartSpace p, u∈closedBall (0 : RealChartSpace p) η → ∀ i, good i t u := by
  classical
  choose r hr δ hδ he using hlocal
  obtain ⟨η,hη,hsmall⟩ := finite_positive_lower_pair r δ hr hδ
  refine ⟨η,hη,?_⟩
  intro t ht htη
  have hall : ∀ᵐ u : RealChartSpace p, ∀ i, u∈closedBall (0 : RealChartSpace p) (r i) → good i t u :=
    ae_all_iff.mpr (fun i => he i t ht (htη.trans_le (hsmall i).2))
  filter_upwards [hall] with u hu
  exact fun h i => hu i (mem_closedBall.mpr ((mem_closedBall.mp h).trans (hsmall i).1))

/-- The material charts may have different sources. Their maps only have
to cover the compact physical marks. All of their conclusions refer to
the same point of the physical mark space and the same original rotation. -/
theorem physical_atlas_registered_raw_full_measure {I A : Type*} [Fintype I] {p : ℕ}
    (X : I → Type*) (domain : (i : I) → Set (X i)) (mark : (i : I) → X i → A)
    (K : Set A) (hcov : ∀ a∈K, ∃ i x, x∈domain i ∧ mark i x=a)
    (good : ℝ → RealChartSpace p → A → Prop)
    (hlocal : ∀ i, ∃ r>0, ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : RealChartSpace p, u∈closedBall (0 : RealChartSpace p) r → ∀ x∈domain i, good t u (mark i x)) :
    ∃ η>0, ∀ t : ℝ, 0<t → t<η →
      ∀ᵐ u : RealChartSpace p, u∈closedBall (0 : RealChartSpace p) η → ∀ a∈K, good t u a := by
  obtain ⟨η,hη,he⟩ := finite_registered_raw_full_measure
    (fun i t u => ∀ x∈domain i, good t u (mark i x)) hlocal
  refine ⟨η,hη,?_⟩
  intro t ht htη
  filter_upwards [he t ht htη] with u hu
  intro hb a ha
  obtain ⟨i,x,hx,rfl⟩ := hcov a ha
  exact hu hb i x hx

/-- Selecting one member of the full-measure set also retains any prior
full-measure conditions expressed on the decoded physical parameter. -/
theorem choose_registered_raw_from_full_measure {p : ℕ} {Q : Type*}
    (decode : RealChartSpace p → Q) (good : RealChartSpace p → Prop) {η : ℝ} (hη : 0<η)
    (h : ∀ᵐ u : RealChartSpace p, u∈closedBall (0 : RealChartSpace p) η → good u)
    (r : ℝ) (hr : 0<r) (prior : Q → Prop) (hprior : ∀ᵐ u : RealChartSpace p, prior (decode u)) :
    ∃ u∈ball (0 : RealChartSpace p) (min r η), prior (decode u) ∧ good u := by
  have hne : (ball (0 : RealChartSpace p) (min r η)).Nonempty :=
    ⟨0,mem_ball_self (lt_min hr hη)⟩
  obtain ⟨u,hu,hp,hg⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_ball.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and h))
  exact ⟨u,hu,hp,hg (mem_closedBall.mpr ((mem_ball.mp hu).le.trans (min_le_right _ _)))⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.physical_atlas_registered_raw_full_measure
