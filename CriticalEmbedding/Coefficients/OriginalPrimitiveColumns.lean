import CriticalEmbedding.Coefficients.OriginalBasicStressRank
import CriticalEmbedding.Coefficients.NativeNormalEnergySeed
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts

/-! # Unordered material columns of the actual held and residual operators

The source coordinates are fixed by the original stress products and
the material chart. Both members of an off-diagonal pair occur in the
source tensor. Its columns read the held measurements, the masked
integer labels, and the four-harmonic residual at the same mark. -/

noncomputable section

open Bundle Set Function Matrix Module Submodule Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.NativeStress

open FlagStarRows Continuation MaterialDirection RewrittenPrefix Incidence Stress

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n q : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Cot" x => (TangentSpace I x →L[ℝ] ℝ)
local notation "Coeff" n:max => (Fin (Nat.choose (n + 1) 2) → ℝ)

private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

/-- Synthesize an original stress using the same unordered indexing
as the material square reader. -/
def originalStressSynthesis (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source) :
    Coeff n →ₗ[ℝ] Old x :=
  let β := materialChartBasis b hx
  ∑ i, ∑ j, (LinearMap.proj (stressCoordinateIndex n (Sym2.mk i j)) : Coeff n →ₗ[ℝ] ℝ).smulRight
    (stressProductProbe x (β i) (β j))

theorem originalStressSynthesis_apply (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (v : Coeff n) :
    originalStressSynthesis b hx v =
      ∑ i, ∑ j, materialStressEntries n v i j • stressProductProbe x (materialChartBasis b hx i) (materialChartBasis b hx j) := by
  simp only [originalStressSynthesis,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl

theorem originalStressSynthesis_surjective (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source) :
    Surjective (originalStressSynthesis b hx) := by
  intro v
  let B := materialCoframe b hx
  let σ := Stress.referenceNormalSprayStressQuadratic I M x
  let F := HeldPencil.bilinear σ v
  let A := LinearMap.BilinForm.toMatrix B F
  have hs : A.IsSymm := by
    ext i j
    change A j i = A i j
    simpa only [A, LinearMap.BilinForm.toMatrix_apply] using
      (HeldPencil.bilinear_symm σ v (B j) (B i))
  let w (i : Fin ((n+1).choose 2)) := symmetricEntries A hs ((stressCoordinateIndex n).symm i)
  have hw (i j : Fin n) : materialStressEntries n w i j = F (B i) (B j) := by
    change symmetricEntries A hs ((stressCoordinateIndex n).symm (stressCoordinateIndex n (Sym2.mk i j))) = _
    rw [Equiv.symm_apply_apply]
    change A i j = F (B i) (B j)
    simp only [A, LinearMap.BilinForm.toMatrix_apply]
  refine ⟨w,?_⟩
  rw [originalStressSynthesis_apply]
  simp only [hw]
  exact stress_eq_sum_material_products b hx v

/-- The inverse takes the genuine symmetric coefficient of this
tensor; surjectivity follows from the product expansion and equal
dimensions give injectivity without a rank convention for off-diagonals. -/
def originalStressCoordinates (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source) :
    Old x ≃ₗ[ℝ] Coeff n := by
  have he : finrank ℝ E = n := by simpa using b.equivFun.finrank_eq
  have hd : finrank ℝ (Coeff n) = finrank ℝ (Old x) := by
    change finrank ℝ (Coeff n) = finrank ℝ (SymmetricSquare E)
    rw [Module.finrank_fin_fun,symmetricSquare_finrank,he]
    simp [Nat.choose_two_right,Nat.mul_comm]
  have hs := originalStressSynthesis_surjective b hx
  exact (LinearEquiv.ofBijective (originalStressSynthesis b hx)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩).symm

theorem originalStressCoordinates_synthesis (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (v : Coeff n) : (originalStressCoordinates b hx).symm v = originalStressSynthesis b hx v := rfl

/-- A single original diagonal contracts to the actual unordered square
row of the covector. The identity is linear in the whole stress. -/
theorem originalStressCoordinates_square (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (ξ : Cot x) (v : Coeff n) :
    originalSquare (I := I) x ξ ((originalStressCoordinates b hx).symm v) =
      dotProduct (materialSquareRow ((materialCoframe b hx).equivFun ξ)) v := by
  rw [originalStressCoordinates_synthesis,originalStressSynthesis_apply,materialSquareRow_apply]
  simp only [map_sum,map_smul,smul_eq_mul,originalSquare_product]
  change (∑ i, ∑ j, materialStressEntries n v i j * (ξ (materialChartBasis b hx i) * ξ (materialChartBasis b hx j))) =
    ∑ i, ∑ j, materialStressEntries n v i j * ((materialCoframe b hx).repr ξ i * (materialCoframe b hx).repr ξ j)
  simp only [materialCoframe_repr]

/-- Mixed read of the corresponding original stress, normalized so that
the diagonal has precisely the original contraction. -/
theorem originalStressCoordinates_mixed (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (ξ η : Cot x) (v : Coeff n) :
    let F := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic I M x) ((originalStressCoordinates b hx).symm v)
    let B := materialCoframe b hx
    F ξ η = materialStress n v (B.equivFun ξ) (B.equivFun η) := by
  intro F B
  have diag (u : Cot x) : F u u = materialStress n v (B.equivFun u) (B.equivFun u) := by
    rw [show F u u = originalSquare (I := I) x u ((originalStressCoordinates b hx).symm v) from
      HeldPencil.bilinear_diagonal _ _ _, originalStressCoordinates_square,materialSquareRow_apply]
  have hs : F η ξ = F ξ η := HeldPencil.bilinear_symm _ _ _ _
  have ht := materialStress_symm v (B.equivFun η) (B.equivFun ξ)
  have hadd := diag (ξ+η)
  simp only [map_add,LinearMap.add_apply,ContinuousLinearMap.add_apply] at hadd
  linarith only [hadd,diag ξ,diag η,hs,ht]

/-- The original stress vector that tests one column of the full
installation. Both held and residual targets use this same vector. -/
def originalPrimitiveStress (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (h : Fin ((n+1).choose 2)) : Old x :=
  (originalStressCoordinates b hx).symm (Pi.single h 1)

theorem originalPrimitiveStress_square (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (ξ : Cot x) (h : Fin ((n+1).choose 2)) :
    originalSquare (I := I) x ξ (originalPrimitiveStress b hx h) =
      materialSquareRow ((materialCoframe b hx).equivFun ξ) h := by
  rw [originalPrimitiveStress,originalStressCoordinates_square]
  simp [dotProduct,Pi.single_apply]

/-- Two linear measurements with the same columns agree on every
original stress and, in particular, on the whole held or residual kernel. -/
theorem originalPrimitiveStress_ext {Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source) (L R : Old x →ₗ[ℝ] Y)
    (hp : ∀ h, L (originalPrimitiveStress b hx h) = R (originalPrimitiveStress b hx h)) : L=R := by
  ext v
  let e := originalStressCoordinates b hx
  have sum (w : Coeff n) : (∑ h, w h • Pi.single h (1 : ℝ)) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have expand : (∑ h, e v h • originalPrimitiveStress b hx h) = v := by
    change (∑ h, e v h • e.symm (Pi.single h 1)) = v
    calc
      _ = e.symm (∑ h, e v h • Pi.single h 1) := by simp only [map_sum,map_smul]
      _ = v := by rw [sum,e.symm_apply_apply]
  calc
    L v = L (∑ h, e v h • originalPrimitiveStress b hx h) := congrArg L expand.symm
    _ = R (∑ h, e v h • originalPrimitiveStress b hx h) := by simp only [map_sum,map_smul,hp]
    _ = R v := congrArg R expand

section Native

open Incidence.MasterGroup Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.OldRows Incidence.FundedBaseline Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

variable {pos : 0<n} (D : NativeInventory I M n pos)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)

def terminalCovector (x : M) (l : OldLine n) : Cot x := mvfderiv I (installedOptionalScalar D raw z l) x

theorem terminalCovector_formula (x : M) (l : OldLine n) :
    terminalCovector D raw z x l = mvfderiv I
      (fun y => dotProduct (fun j => (z.oldRows l j : ℝ)) (masterSlowMap (fundedTorusAxis n) raw y)) x := by
  apply congrArg (fun F : M → ℝ => mvfderiv I F x)
  exact funext (oldScalar_eq_integer_read (fundedTorusAxis n) z raw l)

/-- Every actual choice of p old integer rows spans exactly the image
of the same full basic derivative. The assertion survives all one-rank
drops of that derivative. -/
theorem terminalCovector_span (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (a : Fin (n/20) ↪ OldLine n) :
    span ℝ (range fun i => terminalCovector D raw z x (a i)) =
      span ℝ (range (originalBasicCovectors D raw x .full)) := by
  rw [show originalBasicCovectors D raw x .full =
    (fun j : Fin (n/20) => mvfderiv I (fun y => masterSlowMap (fundedTorusAxis n) raw y j) x) from rfl]
  simp only [terminalCovector_formula]
  with_unfolding_all
    exact materialCharacterSpan (M := M) (I := I) (p := n/20) z.oldRows a
      (z.primeTests.fullMinor a) (masterSlowMap (fundedTorusAxis n) raw) x
      ((masterSlowMap_smooth _ raw hf).mdifferentiable (by simp) x)

theorem terminalCovector_finset_span (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (s : Finset (OldLine n)) (hs : s.card=n/20) :
    span ℝ (terminalCovector D raw z x '' (s : Set (OldLine n))) =
      span ℝ (range (originalBasicCovectors D raw x .full)) := by
  let e : Fin (n/20) ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  let a : Fin (n/20) ↪ OldLine n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have him : range (fun i => terminalCovector D raw z x (a i)) = terminalCovector D raw z x '' (s : Set _) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨a i,(e i).property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e.symm ⟨j,hj⟩,congrArg (terminalCovector D raw z x)
        (congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩))⟩
  rw [← him]
  exact terminalCovector_span D raw z hf x a

theorem terminalCovector_full_image (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (x : M)
    (a : Fin (n/20) ↪ OldLine n) :
    span ℝ (range fun j => (terminalCovector D raw z x (a j)).toLinearMap) =
      (mvfderiv I (masterSlowMap (fundedTorusAxis n) raw) x).toLinearMap.dualMap.range := by
  simp only [terminalCovector_formula]
  exact materialCharacterDualImage z.oldRows a (z.primeTests.fullMinor a)
    (masterSlowMap (fundedTorusAxis n) raw) x ((masterSlowMap_smooth _ raw hf).mdifferentiable (by simp) x)

variable (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)

/-- The actual marked Fourier vector combines the two frequencies in
the acceleration's energy coordinates. -/
def terminalFourierVector {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (angle : Fin (n/20) → Real.Angle) (l : OldLine n) : Y :=
  C l (accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows l) angle)))

def originalFourierResidual {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (x : M) (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (angle : Fin (n/20) → Real.Angle) : Old x →ₗ[ℝ] Y :=
  ∑ l, (originalMaskedOptional D raw z sf ds x l).toLinearMap.smulRight (terminalFourierVector z C angle l)

theorem originalFourierResidual_apply {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (x : M) (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (angle : Fin (n/20) → Real.Angle) (v : Old x) :
    originalFourierResidual D raw z sf ds x C angle v =
      ∑ l, (installedOptionalMask D sf ds l x * originalSquare (I := I) x (terminalCovector D raw z x l) v) •
        terminalFourierVector z C angle l := by
  simp only [originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,
    originalMaskedOptional,ContinuousLinearMap.smul_apply,smul_eq_mul,terminalCovector]

/-- At the chosen chart the optional column is the literal masked
material square read at its original unordered coordinate. -/
theorem originalPrimitive_masked (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (l : OldLine n) (h : Fin ((n+1).choose 2)) :
    originalMaskedOptional D raw z sf ds x l (originalPrimitiveStress b hx h) =
      installedOptionalMask D sf ds l x * materialSquareRow ((materialCoframe b hx).equivFun (terminalCovector D raw z x l)) h := by
  change _ * originalSquare (I := I) x (terminalCovector D raw z x l) (originalPrimitiveStress b hx h) = _
  rw [originalPrimitiveStress_square]

def residualPrimitiveColumn {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (angle : Fin (n/20) → Real.Angle) (h : Fin ((n+1).choose 2)) : Y :=
  ∑ l, (installedOptionalMask D sf ds l x * materialSquareRow
    ((materialCoframe b hx).equivFun (terminalCovector D raw z x l)) h) • terminalFourierVector z C angle l

theorem originalPrimitive_residual {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (angle : Fin (n/20) → Real.Angle) (h : Fin ((n+1).choose 2)) :
    originalFourierResidual D raw z sf ds x C angle (originalPrimitiveStress b hx h) =
      residualPrimitiveColumn D raw z sf ds b hx C angle h := by
  rw [originalFourierResidual_apply]
  simp only [originalPrimitiveStress_square,residualPrimitiveColumn]

/-- Entry of the actual installed held matrix on a primitive tensor.
The off-diagonal column reads both ordered entries of the solved row. -/
def heldPrimitiveColumn {T : Type*} [AddCommGroup T] [Module ℝ T]
    (β : Basis (Fin n) ℝ T) (Γ : Fin q → LinearMap.BilinForm ℝ T) (h : Fin ((n+1).choose 2)) :
    Fin q → ℝ :=
  fun a => ∑ i, ∑ j, materialStressEntries n (Pi.single h 1) i j * Γ a (β i) (β j)

theorem originalPrimitive_held (b : Basis (Fin n) ℝ E) {c x : M} (hx : x∈(extChartAt I c).source)
    (L : Old x →ₗ[ℝ] (Fin q → ℝ)) (Γ : Fin q → LinearMap.BilinForm ℝ (TangentSpace I x))
    (hp : ∀ u v j, L (stressProductProbe x u v) j = Γ j u v) (h : Fin ((n+1).choose 2)) :
    L (originalPrimitiveStress b hx h) = heldPrimitiveColumn (materialChartBasis b hx) Γ h := by
  funext a
  rw [originalPrimitiveStress,originalStressCoordinates_synthesis,originalStressSynthesis_apply]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hp,heldPrimitiveColumn]

variable {lo hi : ℝ} (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (codeMatrix : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) (mark : PaidMark n M lo hi)

/-- Both targets of the actual stress map on one unordered tensor.
This also gives the exact material and Fourier entries needed by a
column-by-column comparison of the physical installation. -/
theorem native_original_primitive_pair {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (b : Basis (Fin n) ℝ E) {c : M}
    (hx : mark.1∈(extChartAt I c).source) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) :
    let L := nativeOriginalHeldOperator D raw z m ρ θ d ds δ codeMatrix code ε mark
    let Γ := nativeCoupledGammaRows D raw z m ρ θ d ds δ codeMatrix code ε mark
    let R := originalFourierResidual D raw z sf ds mark.1 C mark.2.1
    ∀ h, (L.prod R) (originalPrimitiveStress b hx h) =
      (heldPrimitiveColumn (materialChartBasis b hx) Γ h,residualPrimitiveColumn D raw z sf ds b hx C mark.2.1 h) := by
  intro L Γ R h
  apply Prod.ext
  · exact originalPrimitive_held b hx L Γ (native_original_products D raw hf z m ρ θ d ds δ codeMatrix code ε mark) h
  · exact originalPrimitive_residual D raw z sf ds b hx C mark.2.1 h

/-- Equality of primitive columns gives equality on the entire original
domain, so its two projections and their restriction to the held kernel
are simultaneous statements. -/
theorem original_stack_of_primitive_pair {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (b : Basis (Fin n) ℝ E) {c : M}
    (hx : mark.1∈(extChartAt I c).source) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))
    (S : Old mark.1 →ₗ[ℝ] Z) (target : Z ≃ₗ[ℝ] ((Fin (D.beforePulse+1) → ℝ) × Y))
    (col : ∀ h, target (S (originalPrimitiveStress b hx h)) =
      (heldPrimitiveColumn (materialChartBasis b hx) (nativeCoupledGammaRows D raw z m ρ θ d ds δ codeMatrix code ε mark) h,
        residualPrimitiveColumn D raw z sf ds b hx C mark.2.1 h)) :
    target.toLinearMap.comp S = (nativeOriginalHeldOperator D raw z m ρ θ d ds δ codeMatrix code ε mark).prod
      (originalFourierResidual D raw z sf ds mark.1 C mark.2.1) := by
  apply originalPrimitiveStress_ext b hx
  intro h
  exact (col h).trans (native_original_primitive_pair D raw z sf ds m ρ θ d δ codeMatrix code ε mark C b hx hf h).symm

/-- The original metric floor makes the original linear Fourier
compression responsive in every direction on the original held
kernel. Every angular velocity can be prescribed at once on the
same rank-three coefficient spheres. -/
theorem native_original_fourier_tangents {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (κ : ℝ) (hκ : 0<κ)
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ codeMatrix code ε κ)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (rank : ∀ l,3≤finrank ℝ (C l).range) :
    let L := nativeOriginalHeldOperator D raw z m ρ θ d ds δ codeMatrix code ε mark
    ∀ (T : L.ker →ₗ[ℝ] Y) (speed : OldLine n → Y),
      ∃ H : OldLine n → FourEnergy →ₗ[ℝ] Y, H ∈ sphereCoefficientTangents C ∧
        (originalFourierResidual D raw z sf ds mark.1 H mark.2.1).domRestrict L.ker = T ∧
        ∀ l, H l (accelerationEnergyCoordinates
          (fourHarmonicVelocity (markedIntegerAngle (z.oldRows l) mark.2.1))) = speed l := by
  intro L T speed
  let row (l : OldLine n) := (originalMaskedOptional D raw z sf ds mark.1 l).toLinearMap.domRestrict L.ker
  have hsize : (31*n+9)/10 ≤ (Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq hsize
  have hit (w : L.ker) (hw : ∀ l, row l w = 0) : w=0 := by
    by_contra hn
    have hn' : w.val ≠ 0 := fun h => hn (Subtype.ext h)
    have h := floor mark s hs w.val w.property
    have hz (l : OldLine n) : originalMaskedOptional D raw z sf ds mark.1 l w.val = 0 := hw l
    have h' : κ * stressMetricForm metric mark.1 w.val w.val ≤ 0 := by simpa only [hz,zero_pow (by decide : 2≠0),Finset.sum_const_zero] using h
    exact (mul_pos hκ (stressMetricForm_pos metric mark.1 w.val hn')).not_ge h'
  obtain ⟨values,hvalues⟩ := Stress.exists_tensor_sum_of_detects row hit T
  let read (i : OldLine n) : Fin 2 → FourEnergy :=
    ![accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows i) mark.2.1)),
      accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows i) mark.2.1))]
  have hread (i : OldLine n) : LinearIndependent ℝ (read i) :=
    (Stress.fourHarmonic_energy_coordinates accelerationEnergyCoordinates).2.2.1 _
  choose H hrad hval using fun i => Stress.exists_fourColumn_double_reading (C i) (read i) (hread i) (rank i) ![values i,speed i]
  refine ⟨H,?_,?_,fun i => hval i 1⟩
  · intro i _
    change Stress.coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (C i) (H i) = 0
    change (∑ j : Fin 4, inner ℝ (C i (EuclideanSpace.basisFun (Fin 4) ℝ j))
      (H i (EuclideanSpace.basisFun (Fin 4) ℝ j))) = 0
    simp_rw [EuclideanSpace.basisFun_apply]
    exact hrad i
  · apply LinearMap.ext
    intro w
    change originalFourierResidual D raw z sf ds mark.1 H mark.2.1 w.val = T w
    calc
      _ = ∑ i, row i w • H i (read i 0) := by
        simp only [originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply] <;> rfl
      _ = ∑ i, row i w • values i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show H i (read i 0)=values i from hval i 0]
      _ = _ := hvalues w


/-- Realize the preceding tangent by exact fixed-energy coefficients
at this mark. Their actual residual has the specified derivative on
every original held tensor, and the angular derivative readings vary
at the independently prescribed velocities. -/
theorem native_original_fourier_energy_path {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (κ : ℝ) (hκ : 0<κ)
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ codeMatrix code ε κ)
    (C : OldLine n → FourEnergy →ₗ[ℝ] Y) (rank : ∀ l,3≤finrank ℝ (C l).range)
    (R : OldLine n → ℝ) (hR : ∀ l,0<R l)
    (hE : ∀ l, ∑ j : Fin 4, ‖C l (EuclideanSpace.single j 1)‖^2 = (R l)^2) :
    let L := nativeOriginalHeldOperator D raw z m ρ θ d ds δ codeMatrix code ε mark
    ∀ (T : L.ker →ₗ[ℝ] Y) (speed : OldLine n → Y),
      ∃ P : OldLine n → ℝ → FourEnergy →ₗ[ℝ] Y,
        (∀ l, P l 0 = C l) ∧ (∀ l t, ∑ j : Fin 4, ‖P l t (EuclideanSpace.single j 1)‖^2 = (R l)^2) ∧
        (∀ l v, ContDiff ℝ ∞ (fun t => P l t v)) ∧
        (∀ w : L.ker, HasDerivAt (fun t => originalFourierResidual D raw z sf ds mark.1
          (fun l => P l t) mark.2.1 w.val) (T w) 0) ∧
        ∀ l, HasDerivAt (fun t => P l t (accelerationEnergyCoordinates
          (fourHarmonicVelocity (markedIntegerAngle (z.oldRows l) mark.2.1)))) (speed l) 0 := by
  intro L T speed
  obtain ⟨H,hrad,ht,hv⟩ := native_original_fourier_tangents D raw z sf ds m ρ θ d δ codeMatrix code ε mark
    metric κ hκ floor C rank T speed
  let P (l : OldLine n) := coefficientSpherePath (R l) (C l) (H l)
  refine ⟨P,fun l => coefficientSpherePath_zero (hR l) _ _,?_,
    fun l v => coefficientSpherePath_contDiff_apply (hR l) _ _ v ∞,?_,?_⟩
  · intro l t
    exact coefficientSpherePath_energy (hR l) _ _ (hE l) (hrad l (Set.mem_univ l)) t
  · intro w
    have hw := LinearMap.congr_fun ht w
    change originalFourierResidual D raw z sf ds mark.1 H mark.2.1 w.val = T w at hw
    rw [← hw]
    simp only [originalFourierResidual_apply,terminalFourierVector]
    exact HasDerivAt.fun_sum fun l _ =>
      (coefficientSpherePath_hasDerivAt (hR l) (C l) (H l)
        (accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (z.oldRows l) mark.2.1)))).const_smul _
  · intro l
    rw [← hv l]
    exact coefficientSpherePath_hasDerivAt (hR l) (C l) (H l) _

end Native

#print axioms originalStressCoordinates
#print axioms terminalCovector_finset_span
#print axioms native_original_primitive_pair
#print axioms native_original_fourier_tangents
#print axioms native_original_fourier_energy_path

end CriticalEmbedding.Coefficients.NativeStress

