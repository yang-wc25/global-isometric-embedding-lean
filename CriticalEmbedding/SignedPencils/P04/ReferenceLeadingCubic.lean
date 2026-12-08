import CriticalEmbedding.Stress.ReferenceNormalSprayLeadingRows
import CriticalEmbedding.SignedPencils.P04.ActualCubicShapeDerivative

/-! # Feed the reference spray's actual held and residual rows into P04

The reference spray supplies one smooth held row operator and the actual
masked square rows on the stress bundle. At a material mark their pullback
in any finite-dimensional stress coordinates gives the residual shape
derivative used by the cubic and the physical covector estimates.
-/

noncomputable section
open Bundle Manifold Set Filter Module GlobalEmbedding.Paper
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Stress
open scoped ContDiff TensorProduct Topology BigOperators

namespace CriticalEmbedding.SignedPencils.P04

private theorem reference_residual_evaluation {V₀ S₀ E₀ N₀ J : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [NormedAddCommGroup N₀] [InnerProductSpace ℝ N₀] [FiniteDimensional ℝ N₀]
    [Fintype J] (j : S₀ ≃ₗ[ℝ] SymmetricSquare V₀)
    (β : J → StrongDual ℝ V₀) (mask : J → ℝ)
    (inj : E₀ →L[ℝ] N₀) (vel : J → E₀) (v : V₀) (Q : S₀) :
    residualShapeDerivative j β mask inj vel v Q =
      ∑ l,β l v • (mixedStressCovector j (β l) (β l) Q • (mask l • inj (vel l))) := by
  simp only [residualShapeDerivative,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply]

/-- The supported square of the physical covector is precisely its diagonal
mixed-stress reading on the whole symmetric square. -/
theorem supported_square_eq_mixed_diagonal {T S : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare T) (β : StrongDual ℝ T) (q : S) :
    supportedRankCovectorSquare β.toLinearMap (j q) = mixedStressCovector j β β q := by
  let f := (mixedStressCovector j β β).toLinearMap.comp j.symm.toLinearMap
  have he : supportedRankCovectorSquare β.toLinearMap = f := by
    apply (symmetricSquareRelations T).linearMap_qext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change supportedRankCovectorSquare β.toLinearMap (symmetricSquareProduct T u v) =
      mixedStressCovector j β β (j.symm (symmetricSquareProduct T u v))
    rw [supportedRankCovectorSquare_product,mixedStressCovector_apply,j.apply_symm_apply,
      contractionKernelCovectorEval_apply,contractionKernelQuotientMap_product]
    simp only [map_smul,map_add,smul_eq_mul,ContinuousLinearMap.coe_coe]
    ring
  have h := DFunLike.congr_fun he (j q)
  simpa [f] using h

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  NewBatch05.realAngleChartedSpace

private local instance cubicRelationsClosed {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] :
    IsClosed (symmetricSquareRelations T : Set (T ⊗[ℝ] T)) := Submodule.closed_of_finiteDimensional _

private local instance cubicSquareNormed {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] : NormedAddCommGroup (SymmetricSquare T) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations T)

local notation "TMdl" p:arg => (Fin p → EuclideanSpace ℝ (Fin 1))
private local instance cubicTorusChart (p : ℕ) : ChartedSpace (TMdl p) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "S" => SymmetricSquare E

private local instance cubicFiberNormed (y : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber y) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance cubicFiberSpace (y : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber y) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance cubicFiberFinite (y : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber y) :=
  inferInstanceAs (FiniteDimensional ℝ S)

variable {X U W N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

/-- The very same bundle rows that enter the reference normal spray now
give, in literal stress coordinates at every mark, the P04 operator applied
to every residual coefficient velocity and material tangent. The marked
coefficient velocities can in particular be those of the common sphere. -/
theorem reference_spray_rows_compute_cubic_shape_derivative
    (p q k m o : ℕ) (O : Set X) (foot : X → M) (hfoot : ContMDiffOn 𝓘(ℝ,X) I ∞ foot O)
    (θ : X → Fin p → Real.Angle) (hθ : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,TMdl p) ∞ θ O)
    (Ψ : M → Fin p → ℝ) (hΨ : ContMDiff I 𝓘(ℝ,Fin p → ℝ) ∞ Ψ)
    (φ : Fin q → M → ℝ) (hφ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (φ i))
    (b₁ b₂ : Fin 2 → Fin k → Fin p → ℤ) (b₀ : Fin o → Fin p → ℤ)
    (recv : Fin q → Fin 2) (D z : Fin q → X → ℝ) (mask : Fin o → X → ℝ)
    (hD : ∀ i, ContDiffOn ℝ ∞ (D i) O) (hz : ∀ i, ContDiffOn ℝ ∞ (z i) O)
    (hm : ∀ j, ContDiffOn ℝ ∞ (mask j) O) (δ : ℝ)
    (C₀ : Matrix (Fin k) (Fin m) ℝ) (code : Fin q → Fin m → ℝ) :
    let slow := fun (b : Fin p → ℤ) (y : M) => dotProduct (fun i => (b i : ℝ)) (Ψ y)
    let sq := fun (y : M) (g : M → ℝ) (Q : (stressBundleCore I M).Fiber y) =>
      supportedRankCovectorSquare (mfderiv I 𝓘(ℝ) g y).toLinearMap (stressFiberEquiv I M y Q)
    let mode := fun (x : X) (b : Fin p → ℤ) (Q : (stressBundleCore I M).Fiber (foot x)) =>
      (integerRowCharacter b (θ x)).cos * sq (foot x) (slow b) Q
    ∃ B : (x : X) → (stressBundleCore I M).Fiber (foot x) →L[ℝ] (Fin q → ℝ), ∃ ρ : (x : X) → Fin o → (stressBundleCore I M).Fiber (foot x) →L[ℝ] ℝ,
      ContMDiffOn 𝓘(ℝ,X) (I.prod 𝓘(ℝ,S →L[ℝ] (Fin q → ℝ))) ∞
        (fun x => TotalSpace.mk' (S →L[ℝ] (Fin q → ℝ)) (E := fun y : M => (stressBundleCore I M).Fiber y →L[ℝ] (Bundle.Trivial M (Fin q → ℝ)) y) (foot x) (B x)) O ∧
      (∀ l, ContMDiffOn 𝓘(ℝ,X) (I.prod 𝓘(ℝ,S →L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (S →L[ℝ] ℝ) (E := fun y : M => (stressBundleCore I M).Fiber y →L[ℝ] (Bundle.Trivial M ℝ) y) (foot x) (ρ x l)) O) ∧
      (∀ x (Q : (stressBundleCore I M).Fiber (foot x)) i, B x Q i = D i x * sq (foot x) (φ i) Q -
        (δ * z i x) * ∑ l, C₀.mulVec (code i) l *
          (mode x (b₁ (recv i) l) Q + mode x (b₂ (recv i) l) Q + mode x (b₁ (recv i) l + b₂ (recv i) l) Q)) ∧
      (∀ x (Q : (stressBundleCore I M).Fiber (foot x)) l, ρ x l Q = mask l x * sq (foot x) (slow (b₀ l)) Q) ∧
      ∀ (x : X) (j : U ≃ₗ[ℝ] (stressBundleCore I M).Fiber (foot x)) (inj : W →L[ℝ] N) (vel : Fin o → W),
        let β : Fin o → StrongDual ℝ E := fun l => mfderiv I 𝓘(ℝ) (slow (b₀ l)) (foot x)
        let A := residualShapeDerivative (V := E) (j.trans (stressFiberEquiv I M (foot x))) β (fun l => mask l x) inj vel
        ∀ (v : TangentSpace I (foot x)) (Q : U), A v Q = ∑ l, (ρ x l (j Q) * β l v) • inj (vel l) := by
  intro slow sq mode
  obtain ⟨B,ρ,hBs,hρs,hB,hρ⟩ := referenceNormalSpray_exists_smooth_leading_held_masked_rows p q k m o O foot hfoot
    θ hθ Ψ hΨ φ hφ b₁ b₂ b₀ recv D z mask hD hz hm δ C₀ code
  refine ⟨B,ρ,hBs,hρs,hB,hρ,?_⟩
  intro x j inj vel β A v Q
  change E at v
  let j' : U ≃ₗ[ℝ] SymmetricSquare E := j.trans (stressFiberEquiv I M (foot x))
  change (residualShapeDerivative j' β (fun l => mask l x) inj vel) (v : E) Q = _
  rw [reference_residual_evaluation]
  apply Finset.sum_congr rfl
  intro l _
  rw [hρ]
  change β l v • (mixedStressCovector j' (β l) (β l) Q • (mask l x • inj (vel l))) =
    (mask l x * supportedRankCovectorSquare (β l).toLinearMap (j' Q) * β l v) • inj (vel l)
  rw [supported_square_eq_mixed_diagonal,smul_smul,smul_smul]
  congr 1
  ring

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.supported_square_eq_mixed_diagonal
#print axioms CriticalEmbedding.SignedPencils.P04.reference_spray_rows_compute_cubic_shape_derivative
