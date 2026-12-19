import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData

/-! Pure scalar linearity of the elected position and velocity entry readings.
Proved directly from elementary linearity of `HeldPencil.bilinear`,
`physicalFastCovector`, and `gaussianNormalRead` without importing or invoking
nested `ContinuousLinearMap` operator-norm towers (`opening_gaussian_entries`). -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

section PureAlgebra

private theorem sum_mul_add_right {κ : Type*} [Fintype κ] (a b c d : κ → ℝ) :
    (∑ j, (a j * (b j + c j)) * d j) =
      (∑ j, (a j * b j) * d j) + (∑ j, (a j * c j) * d j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sum_mul_smul_right {κ : Type*} [Fintype κ] (c : ℝ) (a b d : κ → ℝ) :
    (∑ j, (a j * (c * b j)) * d j) = c * (∑ j, (a j * b j) * d j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sum_add_mul_right {κ : Type*} [Fintype κ] (a b c d e : κ → ℝ) :
    (∑ j, (a j * (b j + c j) * d j) * e j) =
      (∑ j, (a j * b j * d j) * e j) + (∑ j, (a j * c j * d j) * e j) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sum_smul_mul_right {κ : Type*} [Fintype κ] (c : ℝ) (a b d e : κ → ℝ) :
    (∑ j, (a j * (c * b j) * d j) * e j) = c * (∑ j, (a j * b j * d j) * e j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem paidNormalCovector_add {q m r : ℕ}
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (e₁ e₂ : Fin q → ℝ) (w : Fin (m + 1) → ℝ) :
    paidNormalCovector names (e₁ + e₂) w =
      paidNormalCovector names e₁ w + paidNormalCovector names e₂ w := by
  simp only [paidNormalCovector, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, Pi.add_apply, smul_eq_mul]
  have hsum : (∑ i : Fin m, (e₁ (names.symm (.inl i)) + e₂ (names.symm (.inl i))) * w i.castSucc) =
      (∑ i : Fin m, e₁ (names.symm (.inl i)) * w i.castSucc) +
      (∑ i : Fin m, e₂ (names.symm (.inl i)) * w i.castSucc) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
  rw [hsum]
  ring

private theorem paidNormalCovector_smul {q m r : ℕ}
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (c : ℝ) (e : Fin q → ℝ) (w : Fin (m + 1) → ℝ) :
    paidNormalCovector names (c • e) w = c * paidNormalCovector names e w := by
  simp only [paidNormalCovector, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ring

private theorem weakNormalCovector_add {q m r : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (e₁ e₂ : Fin q → ℝ) (w : W) :
    weakNormalCovector names basis (e₁ + e₂) w =
      weakNormalCovector names basis e₁ w + weakNormalCovector names basis e₂ w := by
  simp only [weakNormalCovector, LinearMap.sum_apply, LinearMap.smul_apply,
    Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => add_mul _ _ _

private theorem weakNormalCovector_smul {q m r : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (c : ℝ) (e : Fin q → ℝ) (w : W) :
    weakNormalCovector names basis (c • e) w = c * weakNormalCovector names basis e w := by
  simp only [weakNormalCovector, LinearMap.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end PureAlgebra

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false

section FiberLinearity
set_option linter.unusedSectionVars false

private theorem gaussianPolarTangent_coord_eq (x : M) (Q : Old x)
    (η : TangentSpace IM x →L[ℝ] ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM x)) (i : Fin n) :
    basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q η) =
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q
        (basis.coord i).toContinuousLinearMap η := by
  let A := (LinearMap.toContinuousLinearMap :
    Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp
    A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) (basis.coord i)

private theorem gaussianPolarTangent_coord_add_right (x : M) (Q : Old x)
    (η₁ η₂ : TangentSpace IM x →L[ℝ] ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM x)) (i : Fin n) :
    basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q (η₁ + η₂)) =
      basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q η₁) +
      basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q η₂) := by
  rw [gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq,
    map_add]

private theorem gaussianPolarTangent_coord_smul_right (x : M) (Q : Old x)
    (c : ℝ) (η : TangentSpace IM x →L[ℝ] ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM x)) (i : Fin n) :
    basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q (c • η)) =
      c * basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q η) := by
  rw [gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq, map_smul, smul_eq_mul]

private theorem gaussianPolarTangent_coord_add_Q (x : M) (Q₁ Q₂ : Old x)
    (η : TangentSpace IM x →L[ℝ] ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM x)) (i : Fin n) :
    basis.coord i (gaussianPolarTangent (n := n) (M := M) x (Q₁ + Q₂) η) =
      basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q₁ η) +
      basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q₂ η) := by
  rw [gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq,
    map_add, LinearMap.add_apply, LinearMap.add_apply]

private theorem gaussianPolarTangent_coord_smul_Q (x : M) (c : ℝ) (Q : Old x)
    (η : TangentSpace IM x →L[ℝ] ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM x)) (i : Fin n) :
    basis.coord i (gaussianPolarTangent (n := n) (M := M) x (c • Q) η) =
      c * basis.coord i (gaussianPolarTangent (n := n) (M := M) x Q η) := by
  rw [gaussianPolarTangent_coord_eq, gaussianPolarTangent_coord_eq, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem sourceSquare_add (x : M) (φ : M → ℝ) (Q₁ Q₂ : Old x) :
    sourceSquare (n := n) (M := M) x φ (Q₁ + Q₂) =
      sourceSquare (n := n) (M := M) x φ Q₁ + sourceSquare (n := n) (M := M) x φ Q₂ := by
  simp only [sourceSquare, map_add, _root_.add_apply]

private theorem sourceSquare_smul (x : M) (φ : M → ℝ) (c : ℝ) (Q : Old x) :
    sourceSquare (n := n) (M := M) x φ (c • Q) =
      c * sourceSquare (n := n) (M := M) x φ Q := by
  simp only [sourceSquare, map_smul, _root_.smul_apply, smul_eq_mul]

private theorem physicalModeCovector_add («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : «D».Inputs → M → ℝ) (x : M) (Q₁ Q₂ : Old x) (a : Angles) (r : Fin (n / 20) → ℤ)
    (v : TangentSpace IM x) :
    physicalModeCovector «D» raw x (Q₁ + Q₂) a r v =
      physicalModeCovector «D» raw x Q₁ a r v + physicalModeCovector «D» raw x Q₂ a r v := by
  simp only [physicalModeCovector, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, sourceSquare_add]
  ring

private theorem physicalModeCovector_smul («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (raw : «D».Inputs → M → ℝ) (x : M) (c : ℝ) (Q : Old x) (a : Angles) (r : Fin (n / 20) → ℤ)
    (v : TangentSpace IM x) :
    physicalModeCovector «D» raw x (c • Q) a r v =
      c * physicalModeCovector «D» raw x Q a r v := by
  simp only [physicalModeCovector, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    smul_eq_mul, sourceSquare_smul]
  ring

private theorem physicalHeldCovectors_add («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (d : RetainedSite n («D».beforePulse + 1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (Q₁ Q₂ : Old x) (a : Angles) (v : TangentSpace IM x) :
    physicalHeldCovectors «D» raw z d δ C code x (Q₁ + Q₂) a v =
      physicalHeldCovectors «D» raw z d δ C code x Q₁ a v +
      physicalHeldCovectors «D» raw z d δ C code x Q₂ a v := by
  funext j
  simp only [physicalHeldCovectors, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.add_apply, Pi.add_apply, smul_eq_mul,
    physicalModeCovector_add]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem physicalHeldCovectors_smul («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (d : RetainedSite n («D».beforePulse + 1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (c : ℝ) (Q : Old x) (a : Angles) (v : TangentSpace IM x) :
    physicalHeldCovectors «D» raw z d δ C code x (c • Q) a v =
      c • physicalHeldCovectors «D» raw z d δ C code x Q a v := by
  funext j
  simp only [physicalHeldCovectors, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.add_apply, Pi.smul_apply, smul_eq_mul,
    physicalModeCovector_smul]
  have hsum : ∀ (w f g h : Fin (count n) → ℝ),
      ∑ l, w l * (c * f l + c * g l + c * h l) = c * ∑ l, w l * (f l + g l + h l) := by
    intro w f g h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  ring

private theorem physicalFastCovector_add_Q {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (Q₁ Q₂ : Old x) (a : Angles) (columns : OldLine n → FourEnergy →L[ℝ] W)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (e : Fin h → ℝ) (v : TangentSpace IM x) :
    physicalFastCovector «D» raw z sf d ds δ C code x (Q₁ + Q₂) a columns names basis e v =
      physicalFastCovector «D» raw z sf d ds δ C code x Q₁ a columns names basis e v +
      physicalFastCovector «D» raw z sf d ds δ C code x Q₂ a columns names basis e v := by
  simp only [physicalFastCovector, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    physicalHeldCovectors_add, map_add]
  rw [sum_mul_add_right]
  ring

private theorem physicalFastCovector_smul_Q {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (c : ℝ) (Q : Old x) (a : Angles) (columns : OldLine n → FourEnergy →L[ℝ] W)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (e : Fin h → ℝ) (v : TangentSpace IM x) :
    physicalFastCovector «D» raw z sf d ds δ C code x (c • Q) a columns names basis e v =
      c * physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e v := by
  simp only [physicalFastCovector, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    physicalHeldCovectors_smul, map_smul, smul_eq_mul]
  rw [sum_mul_smul_right]
  ring

private theorem physicalFastCovector_add_e {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (Q : Old x) (a : Angles) (columns : OldLine n → FourEnergy →L[ℝ] W)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (e₁ e₂ : Fin h → ℝ) (v : TangentSpace IM x) :
    physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis (e₁ + e₂) v =
      physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e₁ v +
      physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e₂ v := by
  simp only [physicalFastCovector, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    paidNormalCovector_add, weakNormalCovector_add]
  rw [sum_add_mul_right]
  ring

private theorem physicalFastCovector_smul_e {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
    (x : M) (Q : Old x) (a : Angles) (columns : OldLine n → FourEnergy →L[ℝ] W)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W) (c : ℝ) (e : Fin h → ℝ) (v : TangentSpace IM x) :
    physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis (c • e) v =
      c * physicalFastCovector «D» raw z sf d ds δ C code x Q a columns names basis e v := by
  simp only [physicalFastCovector, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    paidNormalCovector_smul, weakNormalCovector_smul]
  rw [sum_smul_mul_right]
  ring

end FiberLinearity

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
set_option maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  originalOpeningRiesz cubicKernelCoordinatesEquiv physicalFastCovector

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

private theorem gaussianNormalRead_add_left
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u₁ u₂ v : Cov) :
    P.gaussianNormalRead p x hx names normal (u₁ + u₂) v =
      P.gaussianNormalRead p x hx names normal u₁ v +
      P.gaussianNormalRead p x hx names normal u₂ v := by
  let hs := P.within_support (materialRawDecode (n := n) p, x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names normal p
  have hrow : (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot (u₁ + u₂)) (cot v)).toContinuousLinearMap =
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u₁) (cot v)).toContinuousLinearMap +
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u₂) (cot v)).toContinuousLinearMap := by
    ext Q
    simp only [_root_.add_apply, LinearMap.coe_toContinuousLinearMap',
      packetPolarRow, LinearMap.flip_apply]
    have hcot : cot (u₁ + u₂) = cot u₁ + cot u₂ := ContinuousLinearMap.ext fun t => by
      simp only [cot, ContinuousLinearMap.comp_apply, _root_.add_apply]
    rw [hcot, map_add, LinearMap.add_apply]
  change NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot (u₁ + u₂)) (cot v)).toContinuousLinearMap =
    NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u₁) (cot v)).toContinuousLinearMap +
    NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u₂) (cot v)).toContinuousLinearMap
  rw [hrow, map_add]

private theorem gaussianNormalRead_smul_left
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (c : ℝ) (u v : Cov) :
    P.gaussianNormalRead p x hx names normal (c • u) v =
      c • P.gaussianNormalRead p x hx names normal u v := by
  let hs := P.within_support (materialRawDecode (n := n) p, x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names normal p
  have hrow : (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot (c • u)) (cot v)).toContinuousLinearMap =
      c • (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap := by
    ext Q
    simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      packetPolarRow, LinearMap.flip_apply, smul_eq_mul]
    have hcot : cot (c • u) = c • cot u := ContinuousLinearMap.ext fun t => by
      simp only [cot, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    rw [hcot, map_smul, LinearMap.smul_apply, smul_eq_mul]
  change NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot (c • u)) (cot v)).toContinuousLinearMap =
    c • NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap
  rw [hrow, map_smul]

private theorem gaussianNormalRead_add_right
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v₁ v₂ : Cov) :
    P.gaussianNormalRead p x hx names normal u (v₁ + v₂) =
      P.gaussianNormalRead p x hx names normal u v₁ +
      P.gaussianNormalRead p x hx names normal u v₂ := by
  let hs := P.within_support (materialRawDecode (n := n) p, x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names normal p
  have hrow : (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot (v₁ + v₂))).toContinuousLinearMap =
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v₁)).toContinuousLinearMap +
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v₂)).toContinuousLinearMap := by
    ext Q
    simp only [_root_.add_apply, LinearMap.coe_toContinuousLinearMap',
      packetPolarRow, LinearMap.flip_apply]
    have hcot : cot (v₁ + v₂) = cot v₁ + cot v₂ := ContinuousLinearMap.ext fun t => by
      simp only [cot, ContinuousLinearMap.comp_apply, _root_.add_apply]
    rw [hcot, map_add]
  change NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot (v₁ + v₂))).toContinuousLinearMap =
    NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v₁)).toContinuousLinearMap +
    NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v₂)).toContinuousLinearMap
  rw [hrow, map_add]

private theorem gaussianNormalRead_smul_right
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (c : ℝ) (u v : Cov) :
    P.gaussianNormalRead p x hx names normal u (c • v) =
      c • P.gaussianNormalRead p x hx names normal u v := by
  let hs := P.within_support (materialRawDecode (n := n) p, x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names normal p
  have hrow : (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot (c • v))).toContinuousLinearMap =
      c • (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap := by
    ext Q
    simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
      packetPolarRow, LinearMap.flip_apply, smul_eq_mul]
    have hcot : cot (c • v) = c • cot v := ContinuousLinearMap.ext fun t => by
      simp only [cot, ContinuousLinearMap.comp_apply, _root_.smul_apply]
    rw [hcot, map_smul, smul_eq_mul]
  change NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot (c • v))).toContinuousLinearMap =
    c • NativeNormalCoefficients.coefficients R
      (packetPolarRow (n := n) (M := M) (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap
  rw [hrow, map_smul]

/-- Direct scalar bilinear/trilinear laws of the physical position and velocity
entry readings, with zero nested `ContinuousLinearMap` operator-norm towers. -/
theorem MaterialKernelPatch.opening_entries_scalar_linear
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let Y := CubicKernelCoordinates (Module.Dual ℝ (AtCompression p x hx imm).ker)
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    let k := μ x
    let cot := P.cotangentReindex (MarkAt p x)
      (P.within_support (materialRawDecode (n := n) p,x) hx)
    let T (y : Y) := (P.intrinsicStressAtMark b p x hx imm (R.symm y)).val
    let row (i : Fin n) (v : Cov) (l : Y) :=
      basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 (T l) (cot v))
    let speed (i : Fin n) (ξ v : Cov) (l : Y) :=
      physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        (gaussianValueColumn (f := f) ord radius B k p) names normal
        (P.gaussianNormalRead p x hx names normal ξ v) (basis i)
    (∀ i u₁ u₂ l, row i (u₁ + u₂) l = row i u₁ l + row i u₂ l) ∧
    (∀ i (c : ℝ) u l, row i (c • u) l = c * row i u l) ∧
    (∀ i u l₁ l₂, row i u (l₁ + l₂) = row i u l₁ + row i u l₂) ∧
    (∀ i (c : ℝ) u l, row i u (c • l) = c * row i u l) ∧
    (∀ i ξ₁ ξ₂ v l, speed i (ξ₁ + ξ₂) v l = speed i ξ₁ v l + speed i ξ₂ v l) ∧
    (∀ i (c : ℝ) ξ v l, speed i (c • ξ) v l = c * speed i ξ v l) ∧
    (∀ i ξ v₁ v₂ l, speed i ξ (v₁ + v₂) l = speed i ξ v₁ l + speed i ξ v₂ l) ∧
    (∀ i (c : ℝ) ξ v l, speed i ξ (c • v) l = c * speed i ξ v l) ∧
    (∀ i ξ v l₁ l₂, speed i ξ v (l₁ + l₂) = speed i ξ v l₁ + speed i ξ v l₂) ∧
    (∀ i (c : ℝ) ξ v l, speed i ξ v (c • l) = c * speed i ξ v l) := by
  intro Y R k cot T row speed
  let native := P.intrinsicStressAtMark b p x hx imm
  let col := gaussianValueColumn (f := f) ord radius B k p
  have hT_add : ∀ l₁ l₂ : Y, T (l₁ + l₂) = T l₁ + T l₂ := fun l₁ l₂ =>
    (congrArg Subtype.val ((congrArg native (R.symm.map_add l₁ l₂)).trans (native.map_add _ _))).trans
      (Submodule.coe_add _ _)
  have hT_smul : ∀ (c : ℝ) (l : Y), T (c • l) = c • T l := fun c l =>
    (congrArg Subtype.val ((congrArg native (R.symm.map_smul c l)).trans (native.map_smul c _))).trans
      (Submodule.coe_smul _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u₁ u₂ l
    exact (congrArg (fun η => basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 (T l) η))
      (cot.map_add u₁ u₂)).trans
      (gaussianPolarTangent_coord_add_right k.1.1 (T l) (cot u₁) (cot u₂) basis i)
  · intro i c u l
    exact (congrArg (fun η => basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 (T l) η))
      (cot.map_smul c u)).trans
      (gaussianPolarTangent_coord_smul_right k.1.1 (T l) c (cot u) basis i)
  · intro i u l₁ l₂
    exact (congrArg (fun Q => basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 Q (cot u)))
      (hT_add l₁ l₂)).trans
      (gaussianPolarTangent_coord_add_Q k.1.1 (T l₁) (T l₂) (cot u) basis i)
  · intro i c u l
    exact (congrArg (fun Q => basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 Q (cot u)))
      (hT_smul c l)).trans
      (gaussianPolarTangent_coord_smul_Q k.1.1 c (T l) (cot u) basis i)
  · intro i ξ₁ ξ₂ v l
    exact (congrArg (fun e => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        col names normal e (basis i))
      (gaussianNormalRead_add_left P p x hx names normal ξ₁ ξ₂ v)).trans
      (physicalFastCovector_add_e «D» raw z sf d ds δ C code k.1.1 (T l) k.2 col names normal _ _ (basis i))
  · intro i c ξ v l
    exact (congrArg (fun e => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        col names normal e (basis i))
      (gaussianNormalRead_smul_left P p x hx names normal c ξ v)).trans
      (physicalFastCovector_smul_e «D» raw z sf d ds δ C code k.1.1 (T l) k.2 col names normal c _ (basis i))
  · intro i ξ v₁ v₂ l
    exact (congrArg (fun e => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        col names normal e (basis i))
      (gaussianNormalRead_add_right P p x hx names normal ξ v₁ v₂)).trans
      (physicalFastCovector_add_e «D» raw z sf d ds δ C code k.1.1 (T l) k.2 col names normal _ _ (basis i))
  · intro i c ξ v l
    exact (congrArg (fun e => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        col names normal e (basis i))
      (gaussianNormalRead_smul_right P p x hx names normal c ξ v)).trans
      (physicalFastCovector_smul_e «D» raw z sf d ds δ C code k.1.1 (T l) k.2 col names normal c _ (basis i))
  · intro i ξ v l₁ l₂
    exact (congrArg (fun Q => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2
        col names normal (P.gaussianNormalRead p x hx names normal ξ v) (basis i))
      (hT_add l₁ l₂)).trans
      (physicalFastCovector_add_Q «D» raw z sf d ds δ C code k.1.1 (T l₁) (T l₂) k.2 col names normal _ (basis i))
  · intro i c ξ v l
    exact (congrArg (fun Q => physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2
        col names normal (P.gaussianNormalRead p x hx names normal ξ v) (basis i))
      (hT_smul c l)).trans
      (physicalFastCovector_smul_Q «D» raw z sf d ds δ C code k.1.1 c (T l) k.2 col names normal _ (basis i))

end MaterialPatchProofs

#print axioms MaterialKernelPatch.opening_entries_scalar_linear

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
