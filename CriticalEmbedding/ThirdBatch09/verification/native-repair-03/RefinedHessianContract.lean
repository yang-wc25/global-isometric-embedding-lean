import CriticalEmbedding.ThirdBatch09.RefinedSmoothedComparisonHessianJets

set_option pp.all true
set_option pp.universes true
set_option pp.maxSteps 1000000

noncomputable section
open Set Metric Bundle Manifold IsManifold GlobalEmbedding.Paper
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Installation.NativeAccelerationJets
open Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

private abbrev contractHessianInnerSeminorm (d : ℕ) :
    SeminormedAddCommGroup (E d →L[ℝ] E (criticalDim d)) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := E d) (F := E (criticalDim d))

attribute [local instance 2200] contractHessianInnerSeminorm

private abbrev contractHessianOuterSeminorm (d : ℕ) :
    SeminormedAddCommGroup (E d →L[ℝ] (E d →L[ℝ] E (criticalDim d))) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
    (E := E d) (F := E d →L[ℝ] E (criticalDim d))

attribute [local instance 2200] contractHessianOuterSeminorm

private theorem archivedSmoothedComparisonRefinedHessianJetsType
    (M₀ J L : ℕ) (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 ≤ B →
      ∀ (s : {r : ℝ // 0 < r}) (μ b τ : ℝ), 0 < μ → 0 < b → b ≤ 1 →
        0 < τ → 2*b ≤ τ →
      ∀ (ι : Type*) [Fintype ι] (part : SmoothPartitionOfUnity ι IM M univ)
        (e : ι → OpenPartialHomeomorph M X), (∀ i, e i ∈ maximalAtlas IM ∞ M) →
        part.IsSubordinate (fun i ↦ (e i).source) →
      ∀ θ : ι → X → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) → (∀ i, HasCompactSupport (θ i)) →
        (∀ i, tsupport (θ i) ⊆ (e i).target) →
        (∀ i, ∀ x ∈ tsupport (part i), EqOn (θ i) (fun _ ↦ 1) (ball (e i x) τ)) →
      ∀ F W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ k ≤ 3, ∀ z ∈ atlasTaylorWindow part e i τ,
          ‖iteratedFDeriv ℝ k (W ∘ (e i).symm) z‖ ≤ B) →
      ∀ (D : SymmetricTensorSection (I := IM) (M := M)) (d : OpenPartialHomeomorph M X),
        d ∈ maximalAtlas IM ∞ M → ∀ (c : X) (O : Set X), IsOpen O →
      let ob := nativeChart d c s
      O ⊆ ob.target → (∀ y ∈ O, (part.fintsupport (ob.symm y)).card ≤ L) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k ≤ J+2,
          ‖iteratedFDeriv ℝ k ((part i) ∘ ob.symm) y‖ ≤ P) →
        (∀ y ∈ O, ∀ i ∈ part.fintsupport (ob.symm y), ∀ k, 1 ≤ k → k ≤ J+2 →
          ‖iteratedFDeriv ℝ k ((e i) ∘ ob.symm) y‖ ≤ T^k) →
      let pair := smoothedCorrectionPair M₀ b part e θ W D
      let Fbar : M → Y := fun x ↦ F x + ((s : ℝ)*μ) • pair.1 x
      let f := nativePosition (F ∘ (d.symm : X → M)) c s
      let fbar := nativePosition (Fbar ∘ (d.symm : X → M)) c s
      let u : X → Y := μ⁻¹ • (fbar - f)
      ∀ j ≤ J, ∀ y ∈ O,
        b ^ (j-1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) y‖ ≤ K * B
    := by
  exact exists_smoothed_comparison_refined_hessian_jets (n := n) (M := M) M₀ J L P T hP hT

#check @exists_smoothed_comparison_refined_hessian_jets
#print axioms exists_smoothed_comparison_refined_hessian_jets
#check @archivedSmoothedComparisonRefinedHessianJetsType
#print axioms archivedSmoothedComparisonRefinedHessianJetsType

end CriticalEmbedding.ThirdBatch09
end
