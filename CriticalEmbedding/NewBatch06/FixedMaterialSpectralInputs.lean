import CriticalEmbedding.NewBatch06.FixedMaterialReadings
import CriticalEmbedding.NewBatch06.FixedMaterialCentral

/-! The actual fixed-material matrices on the central line and near its center. -/

noncomputable section
open Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

/-- The four readings of the lifted frame give the joint smoothness and simultaneous
central restriction needed for the physical spectral window. -/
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
        physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) := by
  have hsmooth := eventually_contDiffAt_fixed_material_readings
    j Hmetric Bhat Dshape e ξ r left (p₀, t₀) hjoint
  have hmatch := fixedMaterial_central_readings_eq_reference_pair
    j Hmetric Bhat Dshape e target red ξ₀ r₀ a c₀ c₁ t₀
    (fun s => ξ (p₀, s)) (fun s => r (p₀, s)) (fun s => left (p₀, s)) hcentral
  intro A Q pos cov rowRef Xref Fref X₀ F₀ Xraw Fraw X F b
  have hx (z : P × ℝ) (ν : Fin 2) : X z (b ν) = Xraw z ν :=
    (Fintype.linearCombination_apply_single ℝ (Xraw z) ν 1).trans (one_smul ℝ _)
  have hf (z : P × ℝ) (ν : Fin 2) : F z (b ν) = Fraw z ν :=
    (Fintype.linearCombination_apply_single ℝ (Fraw z) ν 1).trans (one_smul ℝ _)
  refine ⟨?_, ?_, ?_⟩
  · intro ν
    rw [show (fun y => X y (b ν)) = (fun y => Xraw y ν) from funext fun y => hx y ν]
    exact hsmooth.mono fun _ hz => (hz ν).1
  · intro ν
    rw [show (fun y => F y (b ν)) = (fun y => Fraw y ν) from funext fun y => hf y ν]
    exact hsmooth.mono fun _ hz => (hz ν).2
  · filter_upwards [hmatch] with s hs
    unfold physicalRightColumns
    rw [hx (p₀, s) 0, hx (p₀, s) 1, hf (p₀, s) 0, hf (p₀, s) 1]
    exact hs

end CriticalEmbedding.NewBatch06
