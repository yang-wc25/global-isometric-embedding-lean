import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Feedback.HistoryRadialStrata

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

def historyRadialRead {s : ℕ} {Host : Type*} (sheet : Fin s → Host)
    (actual old : Fin s → ℕ) (shape : actual = fun i => old i+1) :
    radialMomentBody old ≃ᵐ (Set.univ.pi (fun i =>
      nativeRadialBodies (fun (_ : Host) k => nativeSamplingUnitBall k) (sheet i) (actual i))) := by
  subst actual
  exact MeasurableEquiv.refl _

theorem history_radial_coordinate {s : ℕ} {Host : Type*} (sheet : Fin s → Host)
    (actual old : Fin s → ℕ) (shape : actual = fun i => old i+1) (θ : radialMomentBody old) (i : Fin s) :
    (historyRadialRead sheet actual old shape θ).val i =
      cast (congrArg (NativeMarkSource 96) (congrFun shape i).symm) (θ.val i) := by
  subst actual
  rfl

#print axioms historyRadialRead
#print axioms history_radial_coordinate

/-- All occupied coordinates, including those of the unobserved
sheets, retain the exact mass used in the joint lemma. -/
theorem history_radial_layouts {n stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (count arityCap : ℕ) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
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
  obtain ⟨q,qp,degree,cap,cp,reserve,price,all⟩ :=
    history_radial_strata par positive count arityCap
  refine ⟨q,qp,degree,cap,cp,reserve,price,?_⟩
  intro s hs old bounded
  obtain ⟨finite,L,pos,size,cells,cost,solve⟩ := all s hs old bounded
  refine ⟨finite,L,pos,size,cells,cost,?_⟩
  intro Host sheet actual shape
  subst actual
  exact ⟨MeasurePreserving.id _,solve⟩

#print axioms history_radial_layouts

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
