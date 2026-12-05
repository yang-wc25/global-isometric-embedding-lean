import CriticalEmbedding.NewBatch05.FourierAngleBridge
import CriticalEmbedding.NewBatch05.TorusPolynomialDensity
import CriticalEmbedding.NewBatch05.TorusSamplingWeights

/-! # Independent consumers of finite Fourier approximation on the physical angular torus -/

noncomputable section

universe u v

open scoped BigOperators
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar

namespace CriticalEmbedding.NewBatch05.ChecksTorusApproximation

private theorem exists_common_support {P J : Type*} [Fintype J]
    (p : J → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) :
    ∃ S : Finset (P → ℤ), ∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S := by
  classical
  refine ⟨Finset.univ.biUnion (fun j => (p j).1.support ∪ (p j).2.support), ?_⟩
  intro j
  constructor
  · intro k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ hk⟩
  · intro k hk
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ hk⟩

private theorem polynomial_on_common_support {P : Type*} [Fintype P]
    (p : ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)) {S : Finset (P → ℤ)}
    (hcos : p.1.support ⊆ S) (hsin : p.2.support ⊆ S) (θ : AngularTorus P) :
    torusPolynomial p θ =
      (∑ k ∈ S, p.1 k * (integerRowCharacter k θ).cos) +
      (∑ k ∈ S, p.2 k * (integerRowCharacter k θ).sin) := by
  exact congrArg₂ (· + ·)
    (p.1.sum_of_support_subset hcos (fun k x => x * (integerRowCharacter k θ).cos)
      (fun _ _ => zero_mul _))
    (p.2.sum_of_support_subset hsin (fun k x => x * (integerRowCharacter k θ).sin)
      (fun _ _ => zero_mul _))

/-- One finite frequency set supports an entire observation family and gives its exact complex Fourier readings. -/
theorem common_spectrum_fourier_readings
    {P J : Type*} [Fintype P] [Fintype J]
    (h : J → C(AngularTorus P, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    let e : UnitAddCircle ≃ₜ Real.Angle :=
      AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
    let angle : UnitAddTorus P ≃ₜ AngularTorus P :=
      Homeomorph.piCongrRight (fun _ : P => e)
    ∃ (S : Finset (P → ℤ))
      (p : J → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ)),
      ∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S ∧
        (∀ θ : AngularTorus P, |torusPolynomial (p j) θ - h j θ| < ε) ∧
        (∀ t : UnitAddTorus P,
          torusPolynomial (p j) (angle t) =
            (∑ k ∈ S, (⟨(p j).1 k, -((p j).2 k)⟩ : ℂ) *
              UnitAddTorus.mFourier k t).re) := by
  classical
  let e : UnitAddCircle ≃ₜ Real.Angle :=
    AddCircle.homeomorphAddCircle (1 : ℝ) (2 * Real.pi) one_ne_zero (by positivity)
  let angle : UnitAddTorus P ≃ₜ AngularTorus P :=
    Homeomorph.piCongrRight (fun _ : P => e)
  choose p hp using fun j => exists_torusPolynomial_uniform_approximation (h j) ε hε
  obtain ⟨S, hS⟩ := exists_common_support p
  refine ⟨S, p, ?_⟩
  intro j
  refine ⟨(hS j).1, (hS j).2, hp j, ?_⟩
  intro t
  change torusPolynomial (p j) (angle t) =
    Complex.reCLM (∑ k ∈ S, (⟨(p j).1 k, -((p j).2 k)⟩ : ℂ) * UnitAddTorus.mFourier k t)
  rw [polynomial_on_common_support (p j) (hS j).1 (hS j).2, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hphase : UnitAddTorus.mFourier k t = ((integerRowCharacter k (angle t)).toCircle : ℂ) :=
    mFourier_eq_physical_integer_character P k t
  rw [hphase, Real.Angle.coe_toCircle, Complex.reCLM_apply, Complex.mul_re]
  simp [sub_eq_add_neg]

/-- The same scalar sampling tables give explicit trigonometric coefficients in every target fiber. -/
theorem sampled_family_frequency_coefficients
    {P : Type*} [Fintype P] (ε δ M : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ (m : ℕ) (τ : Fin m → AngularTorus P)
      (p : Fin m → ((P → ℤ) →₀ ℝ) × ((P → ℤ) →₀ ℝ))
      (S : Finset (P → ℤ)),
      (∀ j, (p j).1.support ⊆ S ∧ (p j).2.support ⊆ S) ∧
      ∀ (Y : Type v) (E : Y → Type u)
        [∀ y, NormedAddCommGroup (E y)] [∀ y, NormedSpace ℝ (E y)]
        (F : ∀ y, AngularTorus P → E y),
        let a : (P → ℤ) → (∀ y, E y) := fun k y =>
          ∑ j, (p j).1 k • F y (τ j)
        let b : (P → ℤ) → (∀ y, E y) := fun k y =>
          ∑ j, (p j).2 k • F y (τ j)
        let Q : ∀ y, AngularTorus P → E y := fun y θ =>
          ∑ k ∈ S, ((integerRowCharacter k θ).cos • a k y +
            (integerRowCharacter k θ).sin • b k y)
        ∀ (y : Y) (θ : AngularTorus P),
          Q y θ = (∑ j, torusPolynomial (p j) θ • F y (τ j)) ∧
          ((∀ j, ‖F y (τ j)‖ ≤ M) →
            (∀ j, dist (τ j) θ < δ → ‖F y (τ j) - F y θ‖ ≤ ε / 2) →
            ‖Q y θ - F y θ‖ < ε) := by
  classical
  obtain ⟨m, τ, p, hw⟩ := exists_torusPolynomial_sampling.{u, _} (P := P) ε δ M hε hδ hM
  obtain ⟨S, hs⟩ := exists_common_support p
  refine ⟨m, τ, p, S, hs, ?_⟩
  intro Y E _ _ F
  dsimp only
  intro y θ
  let x (j : Fin m) := F y (τ j)
  let c (k : P → ℤ) := (integerRowCharacter k θ).cos
  let s (k : P → ℤ) := (integerRowCharacter k θ).sin
  have hexpand (j : Fin m) : torusPolynomial (p j) θ • x j =
      ∑ k ∈ S, (c k • ((p j).1 k • x j) + s k • ((p j).2 k • x j)) := by
    rw [polynomial_on_common_support (p j) (hs j).1 (hs j).2, add_smul,
      Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c, s, smul_smul, mul_comm]
  have hQ : (∑ k ∈ S, (c k • (∑ j, (p j).1 k • x j) + s k • (∑ j, (p j).2 k • x j))) =
      ∑ j, torusPolynomial (p j) θ • x j := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  refine ⟨hQ, fun hnorm hnear => ?_⟩
  calc
    _ = ‖(∑ j, torusPolynomial (p j) θ • x j) - F y θ‖ :=
      congrArg (fun z : E y => ‖z - F y θ‖) hQ
    _ < ε := hw (E y) θ x (F y θ) hnorm hnear

#print axioms mFourier_eq_physical_integer_character
#print axioms exists_torusPolynomial_uniform_approximation
#print axioms exists_torusPolynomial_sampling
#print axioms common_spectrum_fourier_readings
#print axioms sampled_family_frequency_coefficients

end CriticalEmbedding.NewBatch05.ChecksTorusApproximation
