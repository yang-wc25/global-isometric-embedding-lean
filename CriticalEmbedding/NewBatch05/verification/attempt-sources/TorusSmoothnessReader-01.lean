import CriticalEmbedding.NewBatch05.TorusSmoothness

noncomputable section

open Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch05.SmoothnessReader

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

example
    (P : Type*) [Fintype P] (n : ℕ∞ω) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (P → AngleModel) (AngularTorus P) :=
      freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
    (∀ k : P → ℤ,
      ContMDiff 𝓘(ℝ, P → AngleModel) (𝓡 1) n
        (fun θ : AngularTorus P => integerRowCharacter k θ) ∧
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n
        (fun θ : AngularTorus P => (integerRowCharacter k θ).cos) ∧
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n
        (fun θ : AngularTorus P => (integerRowCharacter k θ).sin)) ∧
    ∀ p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ),
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n (torusPolynomial p) :=
  contMDiff_integerRowCharacter_and_torusPolynomial P n

example :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (Fin 1 → AngleModel) (AngularTorus (Fin 1)) :=
      freeFiniteProductChartedSpace (fun _ : Fin 1 => AngleModel) (fun _ : Fin 1 => Real.Angle)
    ContMDiff 𝓘(ℝ, Fin 1 → AngleModel) 𝓘(ℝ, ℝ) ω
      (fun θ : AngularTorus (Fin 1) => (integerRowCharacter (fun _ => -1) θ).sin) :=
  ((contMDiff_integerRowCharacter_and_torusPolynomial (Fin 1) ω).1 _).2.2

example (p : (((Fin 0 → ℤ) →₀ ℝ) × ((Fin 0 → ℤ) →₀ ℝ))) :
    letI : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
    letI : ChartedSpace (Fin 0 → AngleModel) (AngularTorus (Fin 0)) :=
      freeFiniteProductChartedSpace (fun _ : Fin 0 => AngleModel) (fun _ : Fin 0 => Real.Angle)
    ContMDiff 𝓘(ℝ, Fin 0 → AngleModel) 𝓘(ℝ, ℝ) ω (torusPolynomial p) :=
  (contMDiff_integerRowCharacter_and_torusPolynomial (Fin 0) ω).2 p

#print axioms CriticalEmbedding.NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial

end CriticalEmbedding.NewBatch05.SmoothnessReader
