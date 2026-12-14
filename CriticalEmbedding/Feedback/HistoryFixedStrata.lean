import CriticalEmbedding.Feedback.PhysicalFixedCells
import CriticalEmbedding.Feedback.HistoryRadialCells

/-! # Registered angular cells at the installed moment order

The material schedule supplies one degree for the full run. At this
degree the product cells precede all actual labels and the same law
is transported through each original arity equation.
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

theorem history_radial_layouts_at_order (q count arityCap : ℕ) :
    ∃ cap : ℕ, 0 < cap ∧ ∃ reserve : ℝ≥0, 0 < reserve ∧
    ∀ s ≤ count, ∀ old : Fin s → ℕ, (∀ i, old i ≤ arityCap) →
    IsFiniteMeasure (radialMomentHaar old) ∧
    ∃ L : ℕ, 0 < L ∧ L ≤ cap ∧ ∃ cells : Fin L → Set (radialMomentBody old),
      (∀ i, MeasurableSet (cells i) ∧ (reserve:ℝ) ≤ (radialMomentHaar old).real (cells i)) ∧
      ∀ {Host : Type*} (sheet : Fin s → Host) (actual : Fin s → ℕ)
        (shape : actual = fun i => old i+1),
      let law := nativeRadialLaws (H:=Host) (fun _ k => (volume : Measure (NativeMarkSource 96 k)))
      let body := nativeRadialBodies (H:=Host) (fun _ k => nativeSamplingUnitBall k)
      let K := Set.univ.pi (fun i => body (sheet i) (actual i))
      let μ := compactMaterialHaar K (Measure.pi (fun i => law (sheet i) (actual i)))
      let read := historyRadialRead sheet actual old shape
      MeasurePreserving read (radialMomentHaar old) μ ∧
      JointMomentCells K μ q L (fun i => read.symm ⁻¹' cells i) := by
  let μ := fun k => nativeRadialLaw (volume : Measure (NativeMarkSource 96 k))
  let B := fun k => nativeRadialBody (nativeSamplingUnitBall k)
  letI (k : ℕ) := nativeMark_volume_haar k
  letI (k : ℕ) : (μ k).IsAddHaarMeasure :=
    nativeRadialLaw_haar (k:=k) (volume : Measure (NativeMarkSource 96 k))
  obtain ⟨cap,cp,reserve,price,all⟩ :=
    joint_product_cells_at_order (Y:=fun k => NativeMarkSource 96 (k+1)) μ B q count arityCap
      (fun k => (history_radial_sheet k).1) (fun k => (history_radial_sheet k).2.1)
      (fun k => (history_radial_sheet k).2.2)
  refine ⟨cap,cp,⟨reserve,price.le⟩,price,?_⟩
  intro s hs old bounded
  obtain ⟨L,pos,size,cells,openCells,solve⟩ := all s hs old bounded
  refine ⟨(compactMaterialHaar_spec _ _ (isCompact_univ_pi
    (fun i => (history_radial_sheet (old i)).1))).1,L,pos,size,cells,
    fun i => ⟨(openCells i).1.measurableSet,(openCells i).2⟩,?_⟩
  intro Host sheet actual shape
  subst actual
  exact ⟨MeasurePreserving.id _,solve⟩

#print axioms history_radial_layouts_at_order

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
