# Fixed-material inputs for the physical spectral window

H29 assembles three inputs of `exists_uniform_physical_shifted_divisor_reserve` from the actual fixed-material readings. For each opening parameter `z : P × ℝ`, the two covectors `r z 0` and `r z 1` determine two actual position matrices and two actual covector matrices. Coefficients in `Fin 2 → ℝ` take linear combinations of these ordered readings. Evaluating at the two coordinate vectors recovers the readings for that same moving right pair. The two reference matrices use the prescribed central angle, right pair, target basis and reduction. [H25](FixedMaterialReadings.lean) · [H26](FixedMaterialCentral.lean) · [H24](PhysicalRootDivisors.lean)

Proposed source `CriticalEmbedding/NewBatch06/FixedMaterialSpectralInputs.lean`. The sole proposed public declaration is `CriticalEmbedding.NewBatch06.fixedMaterial_spectral_input_germs`. This document specifies the contract for review.

## Complete proposed declaration

```lean
import CriticalEmbedding.NewBatch06.FixedMaterialReadings
import CriticalEmbedding.NewBatch06.FixedMaterialCentral

noncomputable section
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

theorem fixedMaterial_spectral_input_germs
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (target : Basis κ ℝ T) (red : Bhat.ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V)
    (a c₀ c₁ : κ → ℝ) (p₀ : P) (t₀ : ℝ)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (left : P × ℝ → Fin 2 → StrongDual ℝ Bhat.ker)
    (hjoint : ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ ξ z ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z)
    (hcentral :
      let row (v : κ → ℝ) : StrongDual ℝ Bhat.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 t₀, ξ (p₀, s) = ξ₀ ∧ r (p₀, s) = r₀ ∧
        left (p₀, s) = ![row a, row (c₀ + s • c₁)]) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (u : StrongDual ℝ Bhat.ker) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm u : Bhat.ker)
    let pos (β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      (e.coord i) (A β (Q u))
    let cov (angle β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      metricRowCoefficient Hmetric Bhat (mixedStressCovector j angle β)
        (Dshape (e i) (Q u))
    let rowRef (k : κ) : StrongDual ℝ Bhat.ker :=
      (target.coord k).toContinuousLinearMap.comp red
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (rowRef k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov ξ₀ (r₀ ν) (rowRef k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (left z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov (ξ z) (r z ν) (left z h) i
    let X (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (∀ ν : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => X y (b ν)) z) ∧
      (∀ ν : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => F y (b ν)) z) ∧
      (∀ᶠ s in 𝓝 t₀,
        physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
        physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁))

end CriticalEmbedding.NewBatch06
```

## Proof and downstream use

1. Apply H25 once to the parameter space `P × ℝ` at `(p₀,t₀)` with `hjoint`. For every `z,ν`, `Fintype.linearCombination_apply_single` and `one_smul` give `X z (b ν) = Xraw z ν` and `F z (b ν) = Fraw z ν`. Rewriting these evaluations under the functions of `y` gives the two joint smoothness germs in H24's order. [H25 declaration](FixedMaterialReadings.lean) · [Mathlib finite linear combinations](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Finsupp/LinearCombination.html#Fintype.linearCombination_apply_single)
2. Apply H26 once with `(fun s => ξ (p₀,s))`, `(fun s => r (p₀,s))` and `(fun s => left (p₀,s))`. Its three central equalities are exactly `hcentral`. Unfold `physicalRightColumns` and use the same single-coordinate evaluations. The result is H24's simultaneous central match for the actual `X₀,F₀` above. [H26 declaration](FixedMaterialCentral.lean) · [Definition of the ordered complex columns](PhysicalCompatibilityChart.lean)
3. H24 also needs the interval data `l < t₀ < r` and `0 < μ` and the original election's `hzero`, `hbase`, `him`, `hfloor` and `hcenter`, all for these same `X₀,F₀,a,c₀,c₁,t₀`. The latter give the unique central compatibility root, positivity of the central Gram matrix, nonzero imaginary cross entry, a derivative floor over the original interval, and the central value `quadraticSurd q`. The application must retain the common election and opening witnesses. The parameter space for H29 can be an arbitrary real normed space. The later use of H24 requires its existing `CompleteSpace P` assumption. [H24 declaration](PhysicalRootDivisors.lean)

At the geometric application, the chosen material chart must identify `Bhat` and `Dshape` with the actual shape and its material derivative. Its opening must supply the primitive frame germs for the same right lift and the same left reduction. H29 has fixed material data throughout. No hypothesis of H29 specifies the smoothness or the central values of any output matrix.
