import CriticalEmbedding.Feedback.RadialSamplingPrice
import CriticalEmbedding.Feedback.PhysicalMomentCells

/-! # Joint physical slots on the unchanged radial material law

The complete layout is bought before the amplitude and the room.
The angular-radial labels used to estimate bad events are retained as
the original moment nodes. Only the weights are recovered afterward.
-/

noncomputable section
open Set Function Filter MeasureTheory Metric GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical BigOperators Topology ENNReal NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.PhysicalAngles Installation Convergence CriticalEmbedding.Feedback
open GlobalEmbedding.Upgrade
open CriticalEmbedding.SignedPencils.P04

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

theorem history_radial_sheet (k : ℕ) :
    let K := nativeRadialBody (nativeSamplingUnitBall k)
    IsCompact K ∧ Convex ℝ K ∧ (0 : NativeMarkSource 96 (k+1)) ∈ interior K := by
  intro K
  refine ⟨nativeRadialBody_compact (nativeSamplingUnitBall_compact k),
    ((convex_closedBall (0 : NativeMarkSource 96 k) 1).prod
      (convex_Icc (-(1/2:ℝ)) (1/2:ℝ))).linear_preimage (nativeRadialSourceSplit k).toLinearMap,?_⟩
  have op := (isOpen_ball (x:=(0:NativeMarkSource 96 k)) (ε:=1)).prod
    (isOpen_Ioo (a:=(-(1/2:ℝ))) (b:=(1/2:ℝ)))
  have zero : nativeRadialSourceSplit k 0 ∈ ball (0:NativeMarkSource 96 k) 1 ×ˢ
      Ioo (-(1/2:ℝ)) (1/2:ℝ) := by
    rw [map_zero]
    exact ⟨mem_ball_self one_pos,by norm_num,by norm_num⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(nativeRadialSourceSplit k).continuous.continuousAt.eventually
    (op.mem_nhds zero)] with t ht
  exact ⟨ball_subset_closedBall ht.1,ht.2.1.le,ht.2.2.le⟩

#print axioms history_radial_sheet

/-- All occupied coordinates, including those of the unobserved
sheets, retain the exact mass used in the joint lemma. -/
theorem history_radial_strata {n stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (count arityCap : ℕ) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ cap : ℕ, 0 < cap ∧ ∃ reserve : ℝ≥0, 0 < reserve ∧
    ∀ s ≤ count, ∀ old : Fin s → ℕ, (∀ i, old i ≤ arityCap) →
    IsFiniteMeasure (radialMomentHaar old) ∧
    ∃ L : ℕ, 0 < L ∧ L ≤ cap ∧ ∃ cells : Fin L → Set (radialMomentBody old),
      (∀ i, MeasurableSet (cells i) ∧ (reserve:ℝ) ≤ (radialMomentHaar old).real (cells i)) ∧
      JointMomentCells (radialMomentBody old) (radialMomentHaar old) q L cells := by
  let μ := fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))
  let B := fun k => nativeRadialBody (nativeSamplingUnitBall k)
  letI (k : ℕ) := nativeMark_volume_haar k
  letI (k : ℕ) : (μ k).IsAddHaarMeasure :=
    nativeRadialLaw_haar (k:=k) (volume : Measure (NativeMarkSource 96 k))
  obtain ⟨q,qp,degree,cap,cp,reserve,price,all⟩ :=
    joint_product_cells (Y:=fun k => NativeMarkSource 96 (k+1)) μ B par positive count arityCap
      (fun k => (history_radial_sheet k).1) (fun k => (history_radial_sheet k).2.1)
      (fun k => (history_radial_sheet k).2.2)
  refine ⟨q,qp,degree,cap,cp,⟨reserve,price.le⟩,price,?_⟩
  intro s hs old bounded
  obtain ⟨L,pos,size,cells,openCells,solve⟩ := all s hs old bounded
  refine ⟨(compactMaterialHaar_spec _ _ (isCompact_univ_pi
    (fun i => (history_radial_sheet (old i)).1))).1,L,pos,size,cells,
    fun i => ⟨(openCells i).1.measurableSet,(openCells i).2⟩,solve⟩

#print axioms history_radial_strata

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
