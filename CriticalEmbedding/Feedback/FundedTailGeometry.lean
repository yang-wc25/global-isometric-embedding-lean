import CriticalEmbedding.Feedback.FundedTailResponse
import CriticalEmbedding.Feedback.FundedMetricPull

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailGeometry
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailGFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailGFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

local notation "Slot" => (Fin n × Fin n)

local notation "Hess" => (X →L[ℝ] X →L[ℝ] Y)

/-- Both varying readings are fixed continuous linear images of the
first two derivative arrays. In particular the second reading uses
the raw Hessian, without differentiating a normal projection. -/
def fundedTailTangent : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] StrongDual ℝ X) :=
  (ContinuousLinearMap.flipₗᵢ ℝ X Y ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ X Y (StrongDual ℝ Y)) (innerSL ℝ (E:=Y)))

def fundedTailHessian (μ : ℝ) (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    Hess →L[ℝ] (Y →L[ℝ] StrongDual ℝ S) :=
  let read : StrongDual ℝ Y →L[ℝ] Hess →L[ℝ] Form :=
    (ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (StrongDual ℝ X)).comp
      (ContinuousLinearMap.compL ℝ X Y ℝ)
  let pair := (read.comp (innerSL ℝ (E:=Y))).flip
  ((ContinuousLinearMap.compL ℝ Y Form (StrongDual ℝ S))
    (integerFeedbackStressRead j)).comp (μ⁻¹ • pair)

def fundedTailGeometry (μ : ℝ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (M₀ : X → S ≃L[ℝ] StrongDual ℝ S) (z : X) : FundedTailInputs Y X S :=
  (fundedTailTangent (fderiv ℝ G z), fundedTailHessian μ j (fderiv ℝ (fderiv ℝ G) z),
    (M₀ z).toContinuousLinearMap.flip)

theorem fundedTailGeometry_tangent (μ : ℝ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (G : X → Y) (M₀ : X → S ≃L[ℝ] StrongDual ℝ S) (z u : X) :
    (fundedTailGeometry μ j G M₀ z).1.flip u = innerSL ℝ (fderiv ℝ G z u) := rfl

section Read
variable {F : M → Y} {e : OpenPartialHomeomorph M X} {μ : ℝ}
local notation "Fc" => (F ∘ (e.symm : X → M))

theorem fundedTailGeometry_range (N : NormalMeanChart S q F e μ)
    {z : X} (hz : z ∈ N.domain) (dim : q+n = criticalDim n)
    (imm : Injective (fderiv ℝ Fc z)) (v : Y) :
    (fundedTailGeometry μ N.stress Fc N.metric z).1 v = 0 ↔ v ∈ (N.frame z).range := by
  rw [N.funded_frame_range hz dim imm]
  constructor
  · intro zero y hy
    obtain ⟨u,rfl⟩ := hy
    exact congrArg (fun φ : StrongDual ℝ X ↦ φ u) zero
  · intro normal
    apply ContinuousLinearMap.ext
    intro u
    exact normal _ ⟨u,rfl⟩

theorem fundedTailGeometry_read (N : NormalMeanChart S q F e μ)
    {z : X} (hz : z ∈ N.domain) (sm : ContDiffAt ℝ ∞ Fc z) (d : V) (t : S) :
    (fundedTailGeometry μ N.stress Fc N.metric z).2.1 (N.frame z d) t =
      inner ℝ d (N.row z t) := by
  let w := N.frame z d
  let H := fderiv ℝ (fderiv ℝ Fc) z
  let K := firstJetNormal (fderiv ℝ Fc z)
  let R : Form := ((ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (StrongDual ℝ X))
    ((ContinuousLinearMap.compL ℝ X Y ℝ) (innerSL ℝ w))) H
  have same : integerFeedbackStressRead N.stress (μ⁻¹ • R) =
      (InnerProductSpace.toDual ℝ V d).comp (N.row z) := by
    apply N.nativeSlotMap_injective
    funext i
    let u := nativeSlotBasis n i.1
    let v := nativeSlotBasis n i.2
    change integerFeedbackStressRead N.stress (μ⁻¹ • R)
      (N.stress.symm (symmetricSquareProduct X u v)) =
      inner ℝ d (N.row z (N.stress.symm (symmetricSquareProduct X u v)))
    rw [integerFeedbackStressRead_product,N.shape z hz u v,
      real_inner_smul_right,(N.frame z).adjoint_inner_right]
    have symm : H v u = H u v := (sm.isSymmSndFDerivAt (by simp)).eq v u
    have contact : inner ℝ w (H u v) = inner ℝ w (K.starProjection (H u v)) := by
      have orth : inner ℝ (H u v - K.starProjection (H u v)) w = 0 :=
        Submodule.starProjection_inner_eq_zero _ _ (N.normal z hz d)
      rw [inner_sub_left,sub_eq_zero] at orth
      exact (real_inner_comm _ _).trans (orth.trans (real_inner_comm _ _))
    change (μ⁻¹ * inner ℝ w (H u v) + μ⁻¹ * inner ℝ w (H v u)) / 2 =
      μ⁻¹ * inner ℝ w (K.starProjection (H u v))
    rw [symm,contact]
    ring
  exact congrArg (fun φ : StrongDual ℝ S ↦ φ t) same

end Read

/-- The genuine operator on the whole space of forms is the response
of the linear block system. Neither coordinates nor frame are transferred
to another point in this identity. -/
theorem fundedMetricOne_tail_response (site : Site) (g : MetricG) (i : idx)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    {z : X} (hz : z ∈ N.domain) :
    let G := site.G ∘ ((site.chart i).symm : X → M)
    let C := fundedMetricChart site g i N
    let P := fundedTailGeometry site.slope N.stress G C.metric z
    (fundedTailSystem P).IsInvertible →
    fundedMetricOne site g i N z = fundedTailResponse (integerFeedbackStressRead N.stress) P := by
  intro G C P inv
  let D := NormalMeanChart.fundedDivided site i C
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have chart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have sm : ContDiffAt ℝ ∞ G z :=
    ((smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas chart (N.inside hz))).contDiffAt
  have inj := funded_divided_chart_injective site imm i z (N.inside hz)
  apply ContinuousLinearMap.ext
  intro f
  exact (fundedTailResponse_apply (integerFeedbackStressRead N.stress) P inv
    (D.metric z) (D.positive z hz) rfl (D.row z) (D.onto z hz) (D.frame z)
    (fundedTailGeometry_range D hz dim inj) (fundedTailGeometry_read D hz sm) f).symm

#print axioms fundedTailGeometry_range
#print axioms fundedTailGeometry_read
#print axioms fundedMetricOne_tail_response
end FundedTailGeometry
end CriticalEmbedding.Convergence
end
