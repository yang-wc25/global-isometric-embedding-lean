import CriticalEmbedding.NewBatch09.Normal.SupportedObservationBudget

/-! Joint application of a compact observer price to the same two physical errors. -/

noncomputable section
open Set Bundle Manifold IsManifold
open scoped ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

namespace CriticalEmbedding.NewBatch09

open Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Y" => E (criticalDim n)

/-- Choose one observer price before the metric, both physical maps, forcing,
amplitude, width and input price. The raw error keeps its squared scale. -/
example [IsManifold IM ∞ M] (a d : OpenPartialHomeomorph M D)
    (ha : a ∈ maximalAtlas IM ∞ M) (hd : d ∈ maximalAtlas IM ∞ M)
    (K : Set M) (hK : IsClosed K) (hKa : K ⊆ a.source)
    (B : Set D) (hB : IsCompact B) (hBd : B ⊆ d.target) (J : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _))
        (μ : ℝ) (F N : M → Y) (T : TensorSection (I := IM) (M := M)),
      let change := originalResidual g (F + μ • N) - originalResidual g F
      let Err := (μ ^ 2)⁻¹ • change - T
      let Raw := change - μ ^ 2 • T
      ContDiffOn ℝ ∞ (chartTensorField a Err) a.target →
      ContDiffOn ℝ ∞ (chartTensorField a Raw) a.target →
      closure {x : M | Err x ≠ 0} ⊆ K → closure {x : M | Raw x ≠ 0} ⊆ K →
      ∀ (δ : {r : ℝ // 0 < r}), (δ : ℝ) ≤ 1 → ∀ L : ℝ,
      WeightedJetBound J δ a.target (chartTensorField a Err) L →
      WeightedJetBound J δ a.target (chartTensorField a Raw) (μ ^ 2 * L) →
      WeightedJetBound J δ B (chartTensorField d Err) (C * L) ∧
      WeightedJetBound J δ B (chartTensorField d Raw) (C * (μ ^ 2 * L)) := by
  obtain ⟨C, hC, hall⟩ := exists_chartTensorField_supported_observer_weightedJetBound
    a d ha hd K hK hKa B hB hBd J
  refine ⟨C, hC, ?_⟩
  intro g μ F N T change Err Raw he hr hKe hKr δ hδ L hE hR
  exact ⟨hall Err he hKe δ hδ L hE, hall Raw hr hKr δ hδ (μ ^ 2 * L) hR⟩

/-- The inverse coordinate change τ(z)=z+z³ pulls a constant unit form
back to (τ′)². At z=1 its derivative is 48, ruling out a common first-jet
bound if arbitrarily large positive widths are permitted. -/
example :
    let τ := fun z : ℝ => z + z ^ 3
    let P := fun z : ℝ => nativeRealInner ℝ (deriv τ z) (deriv τ z)
    P 1 = 16 ∧ deriv P 1 = 48 ∧
      ∀ C : ℝ, 0 ≤ C → ∃ δ : ℝ, 0 < δ ∧ C < δ * deriv P 1 := by
  intro τ P
  have ht (z : ℝ) : deriv τ z = 1 + 3 * z ^ 2 :=
    ((hasDerivAt_id' z).add (hasDerivAt_pow 3 z)).deriv
  have hP : P = fun z : ℝ => (1 + 3 * z ^ 2) ^ 2 := by
    funext z
    change deriv τ z * deriv τ z = _
    exact (congrArg (fun t : ℝ => t * t) (ht z)).trans (sq _).symm
  have hinner : HasDerivAt (fun z : ℝ => 1 + 3 * z ^ 2) 6 1 := by
    convert ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 3).const_add 1 using 1; norm_num
  have hder : deriv P 1 = 48 := by
    rw [hP]
    have h := (hinner.fun_pow 2).deriv
    norm_num at h
    exact h
  refine ⟨?_, hder, ?_⟩
  · rw [hP]
    norm_num
  · intro C hC
    refine ⟨C + 1, by linarith, ?_⟩
    rw [hder]
    linarith

set_option pp.deepTerms true
set_option pp.maxSteps 100000

#check @exists_chartTensorField_overlap_weightedJetBound
#check @exists_chartTensorField_supported_observer_weightedJetBound

#print axioms CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_transition
#print axioms CriticalEmbedding.Convergence.Smoothing.bilinearPullback_jet_le
#print axioms CriticalEmbedding.Convergence.Smoothing.tensorAtlasSum_le
#print axioms chartTensorField_eventuallyEq_zero_off_carrier
#print axioms exists_chartTensorField_overlap_weightedJetBound
#print axioms exists_chartTensorField_supported_observer_weightedJetBound

end CriticalEmbedding.NewBatch09
