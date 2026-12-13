import CriticalEmbedding.Feedback.FundedTailGeometry
import CriticalEmbedding.Feedback.FundedTailMetric
import CriticalEmbedding.Feedback.FundedTailSystemInverse

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailInputsJet
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailIJFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailIJFormSpace (n : ℕ) :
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

local notation "Pos" => {v : ℝ // 0 < v}
local notation "Op" => (X →L[ℝ] Y)
local notation "Hess" => (X →L[ℝ] X →L[ℝ] Y)
local notation "Inputs" => FundedTailInputs Y X S
local notation "Tangent" => (Y →L[ℝ] StrongDual ℝ X)
local notation "Shape" => (Y →L[ℝ] StrongDual ℝ S)
local notation "MetricOp" => (S →L[ℝ] StrongDual ℝ S)

/-- A single estimate for the triple, by adding three fixed linear
images in the product space. Prices are independent of the sampled set. -/
theorem exists_funded_tail_inputs_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ L M₀ : ℝ) (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ell : Pos) (U Z : Set X) (G : X → Y)
      (H : X → S ≃L[ℝ] StrongDual ℝ S),
      IsOpen U → Z ⊆ U →
      ForcingJet d ell U Z (fderiv ℝ G) L →
      ForcingJet d ell U Z (fderiv ℝ (fderiv ℝ G)) L →
      ForcingJet d ell U Z (fun x ↦ (H x).toContinuousLinearMap) M₀ →
      ForcingJet d ell U Z (fundedTailGeometry μ j G H) D := by
  let A : Op →L[ℝ] Inputs :=
    (ContinuousLinearMap.inl ℝ Tangent (Shape × MetricOp)).comp fundedTailTangent
  let post := ContinuousLinearMap.inr ℝ Tangent (Shape × MetricOp)
  let B : Hess →L[ℝ] Inputs := post.comp
    ((ContinuousLinearMap.inl ℝ Shape MetricOp).comp (fundedTailHessian μ j))
  let flip : MetricOp →L[ℝ] MetricOp :=
    (ContinuousLinearMap.flipₗᵢ ℝ S S ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let C : MetricOp →L[ℝ] Inputs := post.comp ((ContinuousLinearMap.inr ℝ Shape MetricOp).comp flip)
  let cost := ‖A‖*L + ‖B‖*L + ‖C‖*M₀
  refine ⟨max 0 cost,le_max_left _ _,?_⟩
  intro ell U Z G H op inside first second met
  have left := ForcingJet.linear op inside A first
  have mid := ForcingJet.linear op inside B second
  have right := ForcingJet.linear op inside C met
  refine (ForcingJet.congr op inside
    (ForcingJet.add op inside (ForcingJet.add op inside left mid) right) ?_).increase
      (le_max_right 0 cost)
  intro x _
  change (fundedTailTangent (fderiv ℝ G x),fundedTailHessian μ j (fderiv ℝ (fderiv ℝ G) x),
    (H x).toContinuousLinearMap.flip) =
    ((fundedTailTangent (fderiv ℝ G x),0,0) : Inputs) +
    (0,fundedTailHessian μ j (fderiv ℝ (fderiv ℝ G) x),0) +
    (0,0,(H x).toContinuousLinearMap.flip)
  simp only [Prod.mk_add_mk,add_zero,zero_add]

theorem ForcingJet.funded_tail_restrict
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} {ell : Pos} {U Z U' Z' : Set X} {G : X → V} {L : ℝ}
    (paid : ForcingJet d ell U Z G L) (domain : U' ⊆ U) (sample : Z' ⊆ Z) :
    ForcingJet d ell U' Z' G L :=
  ⟨paid.smooth.mono domain,paid.budget.1.mono domain,paid.budget.2.1,
    fun k hk x hx ↦ paid.budget.2.2 k hk x (sample hx)⟩

/-- The normalized Hessian, not the owner coefficients, bears the
installation slope. The third input is the transpose of the selected
physical metric. -/
theorem exists_funded_tail_system_inputs (ag : BufferedScalarAtlas idx n M)
    (g : MetricG) (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ L : ℝ) (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ c : ℝ, 0 < c ∧
    ∀ site : Site, site.atlas = ag → site.slope = μ →
      ∀ (i : idx) (N : NormalMeanChart S q site.reference (site.chart i) site.σ),
      N.stress = j → N.support ⊆ site.obs i → ∀ ell : Pos, (ell:ℝ) ≤ 1 →
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let C := fundedMetricChart site g i N
      let P := fundedTailGeometry site.slope N.stress G C.metric
      ForcingJet d ell (site.chart i).target (site.obs i) (fderiv ℝ G) L →
      ForcingJet d ell (site.chart i).target (site.obs i) (fderiv ℝ (fderiv ℝ G)) L →
      ForcingJet d ell N.domain N.support P D ∧
      ∀ x ∈ N.support, ∀ t : S, c*‖t‖^2 ≤ (P x).2.2 t t := by
  obtain ⟨M₀,_,c,hc,buy⟩ := exists_funded_tail_metric_price (q:=q) ag g j d
  obtain ⟨D,hd,combine⟩ := exists_funded_tail_inputs_price j μ L M₀ d
  refine ⟨D,hd,c,hc,?_⟩
  intro site eq slope i N stress seen ell unit G C P first second
  obtain ⟨met,positive⟩ := buy site eq i N stress seen ell unit
  refine ⟨?_,positive⟩
  dsimp only [P]
  rw [slope,stress]
  exact combine ell N.domain N.support G C.metric N.openDomain N.buffered
    (first.funded_tail_restrict N.inside seen) (second.funded_tail_restrict N.inside seen) met

#print axioms exists_funded_tail_inputs_price
#print axioms exists_funded_tail_system_inputs
end FundedTailInputsJet
end CriticalEmbedding.Convergence
end
