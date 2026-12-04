import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform control of a prescribed finite jet

The small-coupling step at manuscript lines 1465–1476 requires more than a bound
on the jets: they must approach the jets at the zero coupling uniformly on the
compact material buffers. Only the finite grades fixed before the coupling
choice are asserted here.
-/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Metric Filter
open scoped Topology ContDiff

variable {P E F I : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite I]

omit [NormedSpace ℝ P] in
/-- Jointly continuous spatial jets on a parameter neighborhood and compact
material buffer vary uniformly, with one radius for all labels and finite grades. -/
theorem compactParameterJetsStable (r : ℕ) (f : I → P → E → F)
    (A : Set P) (K : Set E) (p₀ : P) (hA : A ∈ 𝓝 p₀) (hK : IsCompact K)
    (hjet : ∀ i k, k ≤ r → ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ k (f i z.1) z.2) (A ×ˢ K))
    (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ,
      ∀ i k, k ≤ r → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (f i p) x - iteratedFDeriv ℝ k (f i p₀) x‖ < η := by
  let J := I × Fin (r + 1)
  have h₀ : p₀ ∈ A := mem_of_mem_nhds hA
  have hevent (a : J) : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ a.2.val (f a.1 p) x -
        iteratedFDeriv ℝ a.2.val (f a.1 p₀) x‖ < η := by
    obtain ⟨V, hV, hclose⟩ := hK.mem_uniformity_of_prod
      (f := fun p x => iteratedFDeriv ℝ a.2.val (f a.1 p) x)
      (hjet a.1 a.2.val (Nat.le_of_lt_succ a.2.isLt)) h₀ (dist_mem_uniformity hη)
    rw [nhdsWithin_eq_nhds.mpr hA] at hV
    filter_upwards [hV] with p hp
    intro x hx
    simpa only [mem_ofPred_eq, dist_eq_norm] using hclose p hp x hx
  have hall : ∀ᶠ p in 𝓝 p₀, ∀ a : J, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ a.2.val (f a.1 p) x -
        iteratedFDeriv ℝ a.2.val (f a.1 p₀) x‖ < η := eventually_all.mpr hevent
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro p hp i k hk x hx
  exact hball (closedBall_subset_ball (half_lt_self hε) hp)
    (i, ⟨k, Nat.lt_succ_of_le hk⟩) x hx

/-- Actual jointly `C^r` coefficient fields on open charts have finite-jet
stability. The common parameter neighborhood is obtained from compactness;
no global extension of the coefficient fields is required. -/
theorem compactSmoothParameterJetsStable (r : ℕ) (f : I → P × E → F)
    (U : I → Set (P × E)) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) (K : Set E) (hK : IsCompact K)
    (p₀ : P) (h₀ : ∀ i x, x ∈ K → (p₀, x) ∈ U i) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedBall p₀ δ,
      ∀ i k, k ≤ r → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (fun y => f i (p, y)) x -
          iteratedFDeriv ℝ k (fun y => f i (p₀, y)) x‖ < η := by
  obtain ⟨a, ha, hcharts⟩ := compactChartParameterNeighborhood K hK U hU p₀ h₀
  apply compactParameterJetsStable r (fun i p y => f i (p, y))
    (closedBall p₀ a) K p₀ (closedBall_mem_nhds p₀ ha) hK
    (fun i k hk => (continuousOn_spatialIteratedFDeriv r k hk (f i) (U i) (hU i) (hf i)).mono
      (hcharts i)) η hη

#print axioms compactParameterJetsStable
#print axioms compactSmoothParameterJetsStable

end CriticalEmbedding.Coefficients.Continuation
