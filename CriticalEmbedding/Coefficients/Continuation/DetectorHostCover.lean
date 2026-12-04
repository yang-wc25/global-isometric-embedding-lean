import CriticalEmbedding.Coefficients.Continuation.DetectorCode
import CriticalEmbedding.Coefficients.Continuation.CommonElection

/-! The two real aggregate readings at 722–735 and one detector code for
a countable family of supplied marked hosts, at 1237–1247. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold MeasureTheory Set
open scoped ContDiff

/-- The active aggregate and the pivot row may both vary with the marked point.
Both aggregates read the very same code. -/
theorem simultaneousDetectorZerosNull {q m : ℕ} {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [SecondCountableTopology Y]
    (c₁ c₂ : Fin q → Y → ℝ)
    (h₁ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c₁ i))
    (h₂ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (c₂ i))
    (Z : Set Y) (hactive : ∀ x ∈ Z, (∃ i, c₁ i x ≠ 0) ∨ (∃ i, c₂ i x ≠ 0))
    (hdim : Module.finrank ℝ E < m) :
    volume {p : Fin (q * m) → ℝ | ∃ x ∈ Z,
      detectorCodeEquation (m := m) c₁ (p, x) = 0 ∧ detectorCodeEquation (m := m) c₂ (p, x) = 0} = 0 := by
  let Z₁ : Set Y := {x | x ∈ Z ∧ ∃ i, c₁ i x ≠ 0}
  let Z₂ : Set Y := {x | x ∈ Z ∧ ∃ i, c₂ i x ≠ 0}
  have hn₁ := detectorCodeBadParametersNull c₁ h₁ Z₁ (fun _ hx => hx.2) hdim
  have hn₂ := detectorCodeBadParametersNull c₂ h₂ Z₂ (fun _ hx => hx.2) hdim
  apply measure_mono_null _ (measure_union_null hn₁ hn₂)
  rintro p ⟨x, hx, hz₁, hz₂⟩
  rcases hactive x hx with h | h
  · exact Or.inl ⟨x, ⟨hx, h⟩, hz₁⟩
  · exact Or.inr ⟨x, ⟨hx, h⟩, hz₂⟩

/-- For countably many supplied hosts of potentially different dimensions, a
conull set of common codes detects every nominated point on every host. One
such code can be selected in any prescribed positive-measure region. -/
theorem commonCodeOnCountablyManyDetectorHosts {J : Type*} [Countable J] {q m : ℕ}
    (E Y : J → Type*) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, FiniteDimensional ℝ (E j)] [∀ j, TopologicalSpace (Y j)]
    [∀ j, ChartedSpace (E j) (Y j)] [∀ j, IsManifold 𝓘(ℝ, E j) ∞ (Y j)]
    [∀ j, SecondCountableTopology (Y j)] (c₁ c₂ : ∀ j, Fin q → Y j → ℝ)
    (h₁ : ∀ j i, ContMDiff 𝓘(ℝ, E j) 𝓘(ℝ, ℝ) ∞ (c₁ j i))
    (h₂ : ∀ j i, ContMDiff 𝓘(ℝ, E j) 𝓘(ℝ, ℝ) ∞ (c₂ j i))
    (Z : ∀ j, Set (Y j))
    (hactive : ∀ j x, x ∈ Z j → (∃ i, c₁ j i x ≠ 0) ∨ (∃ i, c₂ j i x ≠ 0))
    (hdim : ∀ j, Module.finrank ℝ (E j) < m) :
    let detects := fun (p : Fin (q * m) → ℝ) =>
      ∀ j x, x ∈ Z j → ¬(detectorCodeEquation (m := m) (c₁ j) (p, x) = 0 ∧
        detectorCodeEquation (m := m) (c₂ j) (p, x) = 0)
    (∀ᵐ p ∂volume, detects p) ∧
      ∀ U : Set (Fin (q * m) → ℝ), 0 < volume U → ∃ p ∈ U, detects p := by
  dsimp only
  have hg : ∀ᵐ (p : Fin (q * m) → ℝ) ∂volume, ∀ j x, x ∈ Z j →
      ¬(detectorCodeEquation (m := m) (c₁ j) (p, x) = 0 ∧ detectorCodeEquation (m := m) (c₂ j) (p, x) = 0) := by
    apply ae_all_iff.mpr
    intro j
    have hn := simultaneousDetectorZerosNull (c₁ j) (c₂ j) (h₁ j) (h₂ j)
      (Z j) (hactive j) (hdim j)
    exact (measure_eq_zero_iff_ae_notMem.mp hn).mono fun _ hp x hx hz => hp ⟨x, hx, hz⟩
  refine ⟨hg, ?_⟩
  intro U hU
  exact ((frequently_ae_mem_iff.mpr hU.ne').and_eventually hg).exists

#print axioms simultaneousDetectorZerosNull
#print axioms commonCodeOnCountablyManyDetectorHosts

end CriticalEmbedding.Coefficients.Continuation
