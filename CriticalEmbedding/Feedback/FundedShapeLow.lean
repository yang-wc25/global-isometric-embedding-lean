import CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Filter Function Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Endpoint NewBatch09 Smoothing Installation Installation.FirstJetClass
open Installation.PolarGap Installation.NativeAccelerationJets Installation.TerminalMetricBudget
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Correction.Phase1 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal InnerProductSpace

section FundedShapeLow
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The two maps are smooth on the room. The old second and third rows
and the divided velocity are measured on the actual observation set.
The velocity estimate is relative to the old derivative in every
direction, with the operator norm on the left. -/
structure FundedShapeLow (U Z : Set X) (μ : ℝ) (f g : X → Y) : Prop where
  original : ContDiffOn ℝ ∞ f U
  comparison : ContDiffOn ℝ ∞ g U
  second : ∀ x ∈ Z, ‖ShapeResponse.rawHessian f x‖ ≤ 1/2
  third : ∀ x ∈ Z, ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ 1/2
  velocity : ∀ x ∈ Z, ∀ t : X,
    48 * (‖fderiv ℝ (μ⁻¹ • (g-f)) x‖ * ‖t‖) ≤ ‖fderiv ℝ f x t‖

theorem funded_shape_low_of_native {idx M : Type*} [Fintype idx] [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M] [CompactSpace M]
    [BoundarylessManifold 𝓘(ℝ,X) M]
    {A : BufferedScalarAtlas idx n M} {c : idx → X} {s : {r : ℝ // 0 < r}}
    {F Fbar : M → Y} {μ L a : ℝ}
    (source : NativeReferenceSecondThird A c s (1/2) F)
    (sf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F) (sg : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ Fbar)
    (i : idx) {U : Set X} (inside : U ⊆ (A.nativeCharts c s i).target)
    (first : ∀ x ∈ A.observationSet c s i,
      fderiv ℝ (nativeReferenceMap A c s F i) x ∈ firstJets L a ∧
      ‖fderiv ℝ (μ⁻¹ • (nativeReferenceMap A c s Fbar i - nativeReferenceMap A c s F i)) x‖ ≤ a/48) :
    FundedShapeLow U (A.observationSet c s i) μ
      (nativeReferenceMap A c s F i) (nativeReferenceMap A c s Fbar i) := by
  let e := A.nativeCharts c s i
  have chart := nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have reg (H : M → Y) (sm : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ H) :
      ContDiffOn ℝ ∞ (nativeReferenceMap A c s H i) U := by
    have unscaled : ContDiffOn ℝ ∞ (H ∘ (e.symm : X → M)) e.target :=
      (sm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
    exact (unscaled.mono inside).const_smul ((s:ℝ)⁻¹)
  let f := nativeReferenceMap A c s F i
  let g := nativeReferenceMap A c s Fbar i
  let fc := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
  have centered : fc = fun y ↦ f y - (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) := by
    funext y
    exact smul_sub (s:ℝ)⁻¹ _ _
  have df : fderiv ℝ fc = fderiv ℝ f := by
    funext y
    rw [centered,fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc = ShapeResponse.rawHessian f := congrArg (fderiv ℝ) df
  refine ⟨reg _ sf,reg _ sg,?_,?_,?_⟩
  · intro x hx
    change ‖ShapeResponse.rawHessian f x‖ ≤ 1/2
    rw [← ddf]
    exact (ShapeResponse.raw_jet_norms fc x).1.le.trans (source i x hx).1
  · intro x hx
    change ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖ ≤ 1/2
    rw [← ddf]
    exact (ShapeResponse.raw_jet_norms fc x).2.le.trans (source i x hx).2
  · intro x hx t
    obtain ⟨coercive,small⟩ := first x hx
    calc
      _ ≤ 48 * ((a/48) * ‖t‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (norm_nonneg t)) (by norm_num)
      _ = a * ‖t‖ := by ring
      _ ≤ ‖fderiv ℝ f x t‖ := coercive.2 t

/-- The common first-array lower bound cancels exactly against the
paid displacement. No inverse slope enters this estimate. -/
theorem FundedShapeLow.tangent {U Z : Set X} {f g : X → Y} {μ : ℝ}
    (low : FundedShapeLow U Z μ f g) {x : X} (hx : x ∈ Z) (u v t : X)
    (cost : ‖fderiv ℝ f x t‖ ≤ ‖ShapeResponse.rawHessian f x u v‖) :
    ‖fderiv ℝ (μ⁻¹ • (g-f)) x‖ * ‖t‖ ≤ (1/96:ℝ) * ‖u‖ * ‖v‖ := by
  have paid : 48 * (‖fderiv ℝ (μ⁻¹ • (g-f)) x‖ * ‖t‖) ≤ (1/2:ℝ) * ‖u‖ * ‖v‖ :=
    (low.velocity x hx t).trans (cost.trans (((ShapeResponse.rawHessian f x).le_opNorm₂ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (low.second x hx)
        (norm_nonneg u)) (norm_nonneg v))))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 48)
  exact paid.trans_eq (by ring)

#print axioms funded_shape_low_of_native
#print axioms FundedShapeLow.tangent
end FundedShapeLow
end CriticalEmbedding.Convergence
end
