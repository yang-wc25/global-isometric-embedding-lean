import CriticalEmbedding.Coefficients.Continuation.ActualJetIncidence
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A common raw election for a countable cover of the actual affine bad
incidences. Each entry may have its own marked host and normal target. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory Manifold CriticalEmbedding.Incidence
open scoped Topology ContDiff AtlasParameterInstances

/-- One preassigned affine family on the material manifold supplies one common
conull raw set across all supplied charts. A witness in any subsequent nonempty
open parameter region avoids the covered bad set and every marked incidence
simultaneously. The covering inclusion is explicit. -/
theorem commonAffineAtlasJetElection {p : ℕ} {E H M N K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [Fintype N] [T2Space M] [IsManifold I ∞ M] [Countable K]
    {X B F : K → Type*} [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)]
    [∀ k, FiniteDimensional ℝ (X k)] [∀ k, NormedAddCommGroup (B k)] [∀ k, NormedSpace ℝ (B k)]
    [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)] [∀ k, FiniteDimensional ℝ (F k)]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c : K → M)
    (foot : ∀ k, X k → E) (C : ∀ k, NormalJetChart p (X k) (B k) (N → ℝ × (E →L[ℝ] ℝ)) (F k)
      (markedAffineAtlasJets A coords f₀ (c k) (foot k)))
    (hfoot : ∀ k, ContDiffOn ℝ ∞ (foot k) (C k).host)
    (hchart : ∀ k, MapsTo (foot k) (C k).host (extChartAt I (c k)).target)
    (bad : Set (Fin p → ℝ)) (hcover : bad ⊆ ⋃ k, Prod.fst '' (C k).incidence) :
    volume bad = 0 ∧
      (∀ᵐ q ∂(volume : Measure (Fin p → ℝ)), q ∉ bad ∧ ∀ k (x : X k), (q, x) ∉ (C k).incidence) ∧
      ∀ V : Set (Fin p → ℝ), IsOpen V → V.Nonempty →
        ∃ q ∈ V, q ∉ bad ∧ ∀ k (x : X k), (q, x) ∉ (C k).incidence := by
  let image (k : K) : Set (Fin p → ℝ) := Prod.fst '' (C k).incidence
  have hz (k : K) : volume (image k) = 0 :=
    affineAtlasIncidenceProjectionNull A coords f₀ hf (c k) (foot k) (C k) (hfoot k) (hchart k)
  have hunion : volume (⋃ k, image k) = 0 := measure_iUnion_null hz
  have hg : ∀ᵐ q ∂(volume : Measure (Fin p → ℝ)), q ∉ bad ∧ ∀ k (x : X k), (q, x) ∉ (C k).incidence := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hunion] with q hq
    refine ⟨fun h => hq (hcover h), ?_⟩
    intro k x h
    exact hq (mem_iUnion.mpr ⟨k, ⟨(q, x), h, rfl⟩⟩)
  refine ⟨measure_mono_null hcover hunion, hg, ?_⟩
  intro V hV hne
  exact ((frequently_ae_mem_iff.mpr (hV.measure_pos volume hne).ne').and_eventually hg).exists

#print axioms commonAffineAtlasJetElection

end CriticalEmbedding.Coefficients.Continuation
