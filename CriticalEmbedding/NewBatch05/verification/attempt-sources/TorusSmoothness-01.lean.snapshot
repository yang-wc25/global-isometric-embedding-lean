import CriticalEmbedding.NewBatch05.AngleAtlas
import CriticalEmbedding.Installation.TerminalHaar
import GlobalEmbedding.Paper.FreeFiniteProductManifold
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! # Regularity of the original radian integer characters and finite real polynomials -/

noncomputable section

open Manifold
open CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation.TerminalHaar
open GlobalEmbedding.Paper
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch05

private abbrev AngleModel := EuclideanSpace ℝ (Fin 1)

/-- The physical row, both real readings and the original finite polynomial are
regular at every order in the actual finite product of radian quotient charts. -/
theorem contMDiff_integerRowCharacter_and_torusPolynomial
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
      ContMDiff 𝓘(ℝ, P → AngleModel) 𝓘(ℝ, ℝ) n (torusPolynomial p) := by
  classical
  let _ : ChartedSpace AngleModel Real.Angle := realAngleChartedSpace
  let _ : ChartedSpace (P → AngleModel) (AngularTorus P) :=
    freeFiniteProductChartedSpace (fun _ : P => AngleModel) (fun _ : P => Real.Angle)
  let IT := 𝓘(ℝ, P → AngleModel)
  let e : Diffeomorph (𝓡 1) (𝓡 1) Real.Angle Circle n := realAngleCircleDiffeomorph n
  have hproj (i : P) : ContMDiff IT (𝓡 1) n (fun θ : AngularTorus P => θ i) := by
    dsimp only [IT]
    rw [← free_finite_product_model_eq (fun _ : P => AngleModel)]
    exact contMDiff_apply (Ii := fun _ : P => 𝓡 1) (Mi := fun _ : P => Real.Angle) (i := i)
  let F (i : P) : C^n⟮IT, AngularTorus P; 𝓡 1, Circle⟯ :=
    ⟨fun θ => e (θ i), e.contMDiff.comp (hproj i)⟩
  let G (k : P → ℤ) : C^n⟮IT, AngularTorus P; 𝓡 1, Circle⟯ := ∏ i, F i ^ k i
  let eval (θ : AngularTorus P) : C^n⟮IT, AngularTorus P; 𝓡 1, Circle⟯ →* Circle :=
    (Pi.evalMonoidHom (fun _ : AngularTorus P => Circle) θ).comp ContMDiffMap.coeFnMonoidHom
  let χ : Real.Angle →+ Additive Circle :=
    { toFun := fun t => Additive.ofMul t.toCircle
      map_zero' := Real.Angle.toCircle_zero
      map_add' := Real.Angle.toCircle_add }
  have hvalue (k : P → ℤ) (θ : AngularTorus P) :
      G k θ = (integerRowCharacter k θ).toCircle := by
    change eval θ (∏ i, F i ^ k i) = (χ (∑ i, k i • θ i)).toMul
    rw [map_prod, map_sum, toMul_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_zpow, map_zsmul, toMul_zsmul]
    rfl
  have hrow (k : P → ℤ) :
      ContMDiff IT (𝓡 1) n (fun θ : AngularTorus P => integerRowCharacter k θ) := by
    apply (e.symm.contMDiff.comp (G k).contMDiff).congr
    intro θ
    apply e.injective
    change (integerRowCharacter k θ).toCircle = e (e.symm (G k θ))
    rw [e.apply_symm_apply, hvalue]
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hinc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1) (m := n)
  have hcomplex (k : P → ℤ) : ContMDiff IT 𝓘(ℝ, ℂ) n
      (fun θ : AngularTorus P => ((integerRowCharacter k θ).toCircle : ℂ)) :=
    hinc.comp (e.contMDiff.comp (hrow k))
  have hcos (k : P → ℤ) : ContMDiff IT 𝓘(ℝ, ℝ) n
      (fun θ : AngularTorus P => (integerRowCharacter k θ).cos) := by
    apply (Complex.reCLM.contDiff.contMDiff.comp (hcomplex k)).congr
    intro θ
    simp [Function.comp_def, Real.Angle.coe_toCircle]
  have hsin (k : P → ℤ) : ContMDiff IT 𝓘(ℝ, ℝ) n
      (fun θ : AngularTorus P => (integerRowCharacter k θ).sin) := by
    apply (Complex.imCLM.contDiff.contMDiff.comp (hcomplex k)).congr
    intro θ
    simp [Function.comp_def, Real.Angle.coe_toCircle]
  refine ⟨fun k => ⟨hrow k, hcos k, hsin k⟩, ?_⟩
  intro p
  exact (ContMDiff.sum (s := p.1.support) (fun k _ => contMDiff_const.mul (hcos k))).add
    (ContMDiff.sum (s := p.2.support) (fun k _ => contMDiff_const.mul (hsin k)))

#print axioms contMDiff_integerRowCharacter_and_torusPolynomial

end CriticalEmbedding.NewBatch05
