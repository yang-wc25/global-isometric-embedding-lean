import CriticalEmbedding.Reference.HeightExistence
import CriticalEmbedding.Installation.PulseRotation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A single omitted line for the cancellation argument in manuscript lines 167–174. -/

noncomputable section
open Set Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch02

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Both ends of one diameter are omitted by the smooth unit field. A single
linear map detects the entire field, then rank-nullity supplies the diameter. -/
theorem exists_omitted_antipodes (k : M → E (r + 1))
    (hk : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ k)
    (hunit : ∀ x, ‖k x‖ = 1) (hdim : n < r) :
    ∃ p : E (r + 1), ‖p‖ = 1 ∧ ∀ x, k x ≠ p ∧ k x ≠ -p := by
  let P := E (r + 1) →L[ℝ] (Fin r → ℝ)
  let d := Module.finrank ℝ P
  let e : (Fin d → ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have hnr : Module.finrank ℝ (E n) < r := by simpa using hdim
  obtain ⟨t, ht⟩ := (Reference.ae_linear_projection_avoids_family e k hk hnr).exists
  let A : E (r + 1) →ₗ[ℝ] (Fin r → ℝ) := (e t).toLinearMap
  have hker : A.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let p := NormedSpace.normalize u
  have hp : A p = 0 := by
    change A (‖u‖⁻¹ • u) = 0
    rw [map_smul, LinearMap.mem_ker.mp hu, smul_zero]
  refine ⟨p, NormedSpace.norm_normalize hne, ?_⟩
  intro x
  have hx : k x ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit x]; exact one_ne_zero)
  have hAx : A (k x) ≠ 0 := ht x hx
  constructor
  · intro h
    exact hAx (h ▸ hp)
  · intro h
    apply hAx
    rw [h, map_neg, hp, neg_zero]

/-- The omitted diameter can be chosen together with one positive lower
bound for the rotation denominator on every component of the compact base. -/
theorem exists_omitted_antipodes_with_gap (k : M → E (r + 1))
    (hk : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (r + 1)) ∞ k)
    (hunit : ∀ x, ‖k x‖ = 1) (hdim : n < r) :
    ∃ p : E (r + 1), ∃ ε : ℝ, ‖p‖ = 1 ∧ 0 < ε ∧
      (∀ x, k x ≠ p ∧ k x ≠ -p) ∧ ∀ x, ε ≤ 1 + inner ℝ p (k x) := by
  obtain ⟨p, hp, hav⟩ := exists_omitted_antipodes k hk hunit hdim
  let D (x : M) := 1 + inner ℝ p (k x)
  have hD : Continuous D := continuous_const.add (continuous_const.inner hk.continuous)
  have hpos (x : M) : 0 < D x :=
    Installation.PulseRotation.denominator_pos p (k x) hp (hunit x) (hav x).2
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨p, 1, hp, zero_lt_one, hav, fun x => isEmptyElim x⟩
  · obtain ⟨x, _, hx⟩ :=
      isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set M).Nonempty) hD.continuousOn
    exact ⟨p, D x, hp, hpos x, hav, isMinOn_univ_iff.mp hx⟩

#print axioms exists_omitted_antipodes
#print axioms exists_omitted_antipodes_with_gap

end CriticalEmbedding.NewBatch02
