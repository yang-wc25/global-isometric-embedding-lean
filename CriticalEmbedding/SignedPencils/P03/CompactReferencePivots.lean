import CriticalEmbedding.SignedPencils.P03.OriginalSprayMeasuredRows

/-! # Finite kernel-graph pivots for a compact reference family

The anchor at a mark is the reference compression itself. On a common
closed raw ball, finitely many such anchors cover all the original marks
by compact neighborhoods on which the corresponding right block stays
invertible. The raw basepoint may already come from an earlier election.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01
open scoped ContDiff InnerProductSpace

variable {Q M Z Y : Type*} [PseudoMetricSpace Q] [PseudoMetricSpace M]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The local compact ball for the pivot has a genuine radius in both
variables. Continuity is used only at the original center `(q₀,a)`. -/
private theorem center_pivot_product_ball (C : Q × M → Z →L[ℝ] Y)
    (q₀ : Q) (a : M) (hC : ContinuousAt C (q₀,a)) (ha : Function.Surjective (C (q₀,a))) :
    ∃ r>0, ∀ q∈Metric.closedBall q₀ r, ∀ x∈Metric.closedBall a r,
      (supportedKernelRightBlock (supportedRankKernelChartOperator (C (q₀,a)) ha (C (q,x)))).IsInvertible := by
  let B := C (q₀,a)
  let L : (Z →L[ℝ] Y) →L[ℝ] (B.kerᗮ →L[ℝ] B.kerᗮ) :=
    supportedKernelRightBlock.comp (supportedRankKernelChartOperator B ha)
  have hbase : (L B).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ B.kerᗮ,(supportedRankKernelChartOperator_right B ha).symm⟩
  have he : (fun z => L (C z)) ⁻¹' {D | D.IsInvertible} ∈ 𝓝 (q₀,a) :=
    (L.continuous.continuousAt.comp hC).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hbase)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,half_pos hε,?_⟩
  intro q hq x hx
  apply hball
  rw [Metric.mem_ball,Prod.dist_eq]
  exact (max_le (Metric.mem_closedBall.mp hq) (Metric.mem_closedBall.mp hx)).trans_lt (half_lt_self hε)

/-- One common raw ball and a finite compact refinement of the original
mark set. Each pivot is exactly a center compression of the given family. -/
theorem compact_reference_pivot_cover (C : Q × M → Z →L[ℝ] Y) (q₀ : Q) (K : Set M) (hK : IsCompact K)
    (hC : ∀ a∈K, ContinuousAt C (q₀,a)) (honto : ∀ a∈K, Function.Surjective (C (q₀,a))) :
    ∃ (S : Finset K) (rad : K → ℝ) (ρ : ℝ), 0<ρ ∧
      (∀ a∈K, ∃ i∈S, a∈K∩Metric.closedBall (i : M) (rad i)) ∧
      (∀ i∈S, IsCompact (K∩Metric.closedBall (i : M) (rad i))) ∧
      ∀ i∈S, ∀ q∈Metric.closedBall q₀ ρ, ∀ x∈K∩Metric.closedBall (i : M) (rad i),
        (supportedKernelRightBlock (supportedRankKernelChartOperator (C (q₀,(i : M)))
          (honto i i.property) (C (q,x)))).IsInvertible := by
  classical
  choose rad hrad hblock using fun i : K => center_pivot_product_ball C q₀ i (hC i i.property) (honto i i.property)
  have hcover : K ⊆ ⋃ i : K, Metric.ball (i : M) (rad i) := by
    intro a ha
    exact mem_iUnion.mpr ⟨(⟨a,ha⟩ : K),Metric.mem_ball_self (hrad ⟨a,ha⟩)⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover (fun i : K => Metric.ball (i : M) (rad i))
    (fun _ => Metric.isOpen_ball) hcover
  have lower (s : Finset K) : ∃ r>0, ∀ i∈s, r≤rad i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r,hr,hl⟩ := ih
      refine ⟨min r (rad i),lt_min hr (hrad i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hl j hj)
  obtain ⟨ρ,hρ,hl⟩ := lower S
  refine ⟨S,rad,ρ,hρ,?_,fun i _ => hK.inter_right Metric.isClosed_closedBall,?_⟩
  · intro a ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS ha)
    obtain ⟨hs,hin⟩ := mem_iUnion.mp hi
    exact ⟨i,hs,ha,Metric.ball_subset_closedBall hin⟩
  · intro i hi q hq x hx
    exact hblock i q (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hq).trans (hl i hi))) x hx.2

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.compact_reference_pivot_cover
