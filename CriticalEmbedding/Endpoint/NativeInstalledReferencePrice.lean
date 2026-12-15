import CriticalEmbedding.Convergence.PhysicalReferenceJetBudget
import CriticalEmbedding.Endpoint.ReferenceWeightEndpoint
import CriticalEmbedding.Installation.NativeEllipticity

/-!
# A reference price fixed by the physical metric and the atlas

The metric gives a common bound on the first derivative in every dilated
chart. The higher rows are the already purchased positive position rows.
Neither the order of the next block nor the choice of the installed map,
centers and scale enters the price.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The first derivative is priced on the physical cutoff before dilation. -/
def nativeInstalledReferencePrice (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M) : ℝ :=
  max 1 (NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff).choose

/-- A single price serves all installations with the prescribed relative
metric estimate. Row zero uses the original metric at the physical point.
Positive rows use the centered position of the very same map at that scale. -/
theorem nativeInstalledReferencePrice_spec
    (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M) :
    1 ≤ nativeInstalledReferencePrice g A ∧
    ∀ F : M → E (criticalDim n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F →
    (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) →
    ∀ (b : ℕ → TransferBlock) (c : «ι» → E n) (s : {r : ℝ // 0 < r}) (G : ℕ),
      max 1 (b 1).grade ≤ G →
      (∀ i, ∀ y ∈ A.observationSet c s i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
        ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) s) y‖ ≤ 1/2) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
        InstalledReferenceRows A b c s F h
          (fun _ _ ↦ nativeInstalledReferencePrice g A) (fun _ _ ↦ nativeInstalledReferencePrice g A) := by
  let quote := NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  have one : 1 ≤ nativeInstalledReferencePrice g A := le_max_left 1 quote.choose
  refine ⟨one,?_⟩
  intro F smooth relative b c s G enough rows h hp hunit
  have paid (i : «ι») (j : ℕ) (hj : j ≤ G) (y : E n) (hy : y ∈ A.observationSet c s i) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) y‖ ≤ nativeInstalledReferencePrice g A := by
    rw [norm_iteratedFDeriv_fderiv,
      nativeReferenceMap_eq_centered_jet A c s F smooth i y hy (j+1) (Nat.succ_ne_zero j)]
    cases j with
    | zero =>
      have physical : c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
        change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
        rwa [nativeOuterCutoff_tsupport] at hy
      have first := quote.choose_spec.2.choose_spec.2 F smooth relative i (c i) s y physical
      change ‖iteratedFDeriv ℝ 1 (nativePosition (F ∘ ((A.chart i).symm : E n → M)) (c i) s) y‖ ≤ _
      rw [norm_iteratedFDeriv_one]
      exact first.1.trans (le_max_right 1 quote.choose)
    | succ k =>
      exact (rows i y hy (k+1) (Nat.succ_pos k) hj).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans one)
  refine ⟨fun i j hj ↦ paid i j (hj.trans ((le_max_left _ _).trans enough)),?_⟩
  intro i j _ hj y hy
  have factor : (h ^ (b 0).ε) ^ (j-1) ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg hp _) (Real.rpow_le_one hp hunit (b 0).ε_pos.le)
  exact (mul_le_of_le_one_left (norm_nonneg _) factor).trans
    (paid i j (hj.trans ((le_max_right _ _).trans enough)) y hy)

#print axioms nativeInstalledReferencePrice_spec

end CriticalEmbedding.Endpoint
