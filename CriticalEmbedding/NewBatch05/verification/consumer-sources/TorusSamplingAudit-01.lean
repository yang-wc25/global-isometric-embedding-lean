import CriticalEmbedding.NewBatch05.TorusSamplingWeights

universe u

open CriticalEmbedding.NewBatch05 CriticalEmbedding.Installation.TerminalHaar
open scoped BigOperators

example {P : Type*} [Fintype P] (ε δ M : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (θ : AngularTorus P) (v : Fin m → E) (w : E),
        (∀ j, ‖v j‖ ≤ M) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε :=
  exists_torusPolynomial_sampling (P := P) ε δ M hε hδ hM

example (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus (Fin 0))
      (p : Fin m → ((Fin 0 → ℤ) →₀ ℝ) × ((Fin 0 → ℤ) →₀ ℝ)),
      (∀ (θ : AngularTorus (Fin 0)) (v : Fin m → ℝ) (w : ℝ),
        (∀ j, ‖v j‖ ≤ 0) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε) ∧
      (∀ (θ : AngularTorus (Fin 0)) (v : Fin m → ℂ) (w : ℂ),
        (∀ j, ‖v j‖ ≤ 0) →
        (∀ j, dist (τ j) θ < δ → ‖v j - w‖ ≤ ε / 2) →
        ‖(∑ j, torusPolynomial (p j) θ • v j) - w‖ < ε) := by
  obtain ⟨m, τ, p, h⟩ :=
    exists_torusPolynomial_sampling (P := Fin 0) ε δ 0 hε hδ le_rfl
  exact ⟨m, τ, p, h ℝ, h ℂ⟩

#check @exists_torusPolynomial_sampling
#print axioms exists_torusPolynomial_sampling
