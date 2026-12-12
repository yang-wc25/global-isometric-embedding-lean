import CriticalEmbedding.Coefficients.NativeGaussianSpeedContraction
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicFailureCharts

/-! The physical cubic target of the continued signed frame. At the
elected mark it agrees on the entire zeroth-value fiber with the
submersive frozen observation. -/

noncomputable section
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open SignedPencils.P04 CriticalEmbedding.NewBatch06

def pairStructuredReading {I : Type*} [Fintype I]
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ)) : CubicStructuredTarget :=
  physicalCubicTarget (columnsOfRealImag (pair.1 0) (pair.1 1)) (columnsOfRealImag (pair.2 0) (pair.2 1))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "ℓ" => sprayLabel n
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))

open CategoryTheory
open scoped Manifold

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

private abbrev matrixPair (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : UnitMark) (p : Parameter) (i : Label) (j : Fin 2) : Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto
    (materialSpray (f := f) radius B (materialRawDecode (n := n) p) (spraySlow ord v.1) i
      (sprayTwoReads z v i j))

private theorem matrix_column_sum {I J W : Type*} [Fintype I]
    [AddCommGroup W] [Module ℝ W] (names : J ≃ I) (weight : I → ℝ)
    (u v : I → W) (same : ∀ j, u (names j) = v (names j)) :
    (∑ l, weight l • u l) = ∑ l, weight l • v l := by
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨j,rfl⟩ := names.surjective l
  rw [same]

private theorem matrix_residual_eq (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : UnitMark) (p q : Parameter)
    (eq : ∀ i,matrixPair z (f := f) ord radius B v p i 0=matrixPair z (f := f) ord radius B v q i 0) :
    let col := gaussianValueColumn (f := f) ord radius B v
    originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col p l).toLinearMap) v.2=
      originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col q l).toLinearMap) v.2 := by
  intro col
  apply LinearMap.ext
  intro Q
  rw [originalFourierResidual_apply,originalFourierResidual_apply]
  refine matrix_column_sum (ℓ)
    (fun l => installedOptionalMask «D» sf ds l v.1.1 *
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 l) Q)
    (terminalFourierVector z (fun l => (col p l).toLinearMap) v.2)
    (terminalFourierVector z (fun l => (col q l).toLinearMap) v.2) ?_
  intro j
  simp only [col,terminalFourierVector,gaussianValueColumn,sprayTwoReads,Equiv.symm_apply_apply]
  exact eq j

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

open SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))
local notation:max "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

private abbrev MaterialKernelPatch.matrixGroupData {K : Type*} (U : Set ((Parameter×ChartSpace)×K))
    (u : Gamma → (Parameter×ChartSpace)×K → Cov) (r : Gamma → (Parameter×ChartSpace)×K → Fin 2 → Cov)
    (l : Gamma → (Parameter×ChartSpace)×K → Fin 96 → K) : Prop :=
  ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
    (∀ i,matrixPair z (f := f) ord radius B (μ x) p i 0 =
      matrixPair z (f := f) ord radius B (μ x) p' i 0) →
    ∀ v,let c := ((p,x),v); let c' := ((p',x),v)
        (c∈U ↔ c'∈U) ∧ ∀ j,u j c=u j c' ∧ r j c=r j c' ∧ l j c=l j c'


private abbrev MaterialKernelPatch.matrixNormalRead (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u w : Cov) : Fin h → ℝ :=
  let v := μ x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let col := gaussianValueColumn (f := f) ord radius B v p
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun j => (col j).toLinearMap) v.2
  NativeNormalCoefficients.coefficients
    (packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap R).toContinuousLinearMap
    (packetPolarRow v.1.1 (cot u) (cot w)).toContinuousLinearMap

set_option maxHeartbeats 1100000 in
private theorem MaterialKernelPatch.matrixSlope (p q : Parameter) (a : ChartSpace)
    (hp : (p,a)∈P.rawSource) (hq : (q,a)∈P.rawSource)
    (same : ∀ i,matrixPair z (f := f) ord radius B (μ a) p i 0 = matrixPair z (f := f) ord radius B (μ a) q i 0) :
    (P.rawRead (p,a)).1 = (P.rawRead (q,a)).1 := by
  let v := μ a
  let k := sprayMark ord v
  let mc := fun t => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    radius B (materialRawDecode (n := n) t) k
  let col := gaussianValueColumn (f := f) ord radius B v
  let R := fun t => originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col t l).toLinearMap) v.2
  have restrict (t : Parameter) : (R t).domRestrict (Hold k).ker = (mc t).toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [mc,materialCompression,SmallEndpoint.weak,SmallEndpoint.operator_coordinates] <;> rfl
  have eq : R p = R q := matrix_residual_eq «D» raw z sf ds ord radius B v p q same
  have ck : (mc p).toLinearMap = (mc q).toLinearMap := by
    rw [←restrict,←restrict,eq]
  let dp := (materialRawDecode (n := n) p,a)
  let dq := (materialRawDecode (n := n) q,a)
  let J := P.heldCoord a (P.within_support dp hp)
  let F (t : Raw × ChartSpace) :=
    supportedKernelParametrization (P.compression P.center) P.center_onto (P.compression t)
  have im : (F dp).range.map J.toLinearMap = (F dq).range.map J.toLinearMap :=
    (P.kernel_eq dp hp).trans ((congrArg LinearMap.ker ck).trans (P.kernel_eq dq hq).symm)
  apply ContinuousLinearMap.ext
  intro x
  have hx : J (F dp x) ∈ (F dq).range.map J.toLinearMap := by
    rw [← im]
    exact ⟨F dp x, ⟨x, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
  have pair : (y, (P.rawRead (q,a)).1 y) = (x, (P.rawRead (p,a)).1 x) :=
    (supportedRankKernelCoordinates (P.compression P.center)).injective (J.injective hy)
  have fst : y = x := congrArg Prod.fst pair
  subst y
  exact (congrArg Prod.snd pair).symm

/-- The two position matrices and the two derivative matrices evaluate
the full normalized shape on the same two right lifts of this group. -/
def MaterialKernelPatch.movingGaussianMatrices
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (u : Cov) (right : Fin 2 → Cov) (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) :=
  let v := μ x
  let Y := fun i => P.gaussianLeftTensor b q a ha imm p x hx (left i)
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x (P.within_support (materialRawDecode (n := n) p,x) hx))).choose.toContinuousLinearMap
  let e := fun σ => P.matrixNormalRead p x hx names (basis x) u (right σ)
  (fun ν => positionColumns (coords x) (fun j => gaussianPolarTangent v.1.1 (Y j) (cot (right ν))),
   fun σ => covectorColumns (coords x) (fun j => physicalFastCovector «D» raw z sf d ds δ C code
     v.1.1 (Y j) v.2 (gaussianValueColumn (f := f) ord radius B v p) names (basis x) (e σ)))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Use the true velocity at p and the basis and coefficients fixed at
the central mark. This is an equality of the two physical matrices,
before taking symmetric and alternating entries. -/
theorem MaterialKernelPatch.movingGaussianMatrices_fixed
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    {U : Set (Zmark (AtCompression q a ha imm))}
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (fixed : P.matrixGroupData U u right left)
    (p : Parameter) (hp : (p,a)∈P.rawSource)
    (same : ∀ i,matrixPair z (f := f) ord radius B (μ a) p i 0=matrixPair z (f := f) ord radius B (μ a) q i 0)
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (i : Gamma) :
    let c := ((q,a),t)
    let cp := ((p,a),t)
    let v := μ a
    let Y := fun j => P.gaussianLeftTensor b q a ha imm q a ha (left i c j)
    let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source a (P.within_support (materialRawDecode (n := n) q,a) ha))).choose.toContinuousLinearMap
    let e := fun σ => P.matrixNormalRead q a ha names (basis a) (u i c) (right i c σ)
    P.movingGaussianMatrices b q a ha imm names basis coords p a hp (u i cp) (right i cp) (left i cp) =
      (fun ν => positionColumns (coords a) (fun j => gaussianPolarTangent v.1.1 (Y j) (cot (right i c ν))),
       fun σ => covectorColumns (coords a) (fun j => physicalFastCovector «D» raw z sf d ds δ C code v.1.1
         (Y j) v.2 (gaussianValueColumn (f := f) ord radius B v p) names (basis a) (e σ))) := by
  intro c cp v Y cot e
  obtain ⟨hu,hr,hl⟩ := (fixed p q a hp ha same t).2 i
  unfold MaterialKernelPatch.movingGaussianMatrices
  rw [hu,hr,hl]
  have ty (j : Fin 96) : P.gaussianLeftTensor b q a ha imm p a hp (left i c j)=Y j := by
    have slope := P.matrixSlope p q a hp ha same
    dsimp only [Y,MaterialKernelPatch.gaussianLeftTensor]
    rw [slope]
  have normal (σ : Fin 2) : P.matrixNormalRead p a hp names (basis a) (u i c) (right i c σ)=e σ := by
    have eq := matrix_residual_eq «D» raw z sf ds ord radius B (μ a) p q same
    dsimp only [e,MaterialKernelPatch.matrixNormalRead]
    rw [eq]
  simp only [ty,normal] <;> rfl

end MaterialPatchProofs

#print axioms MaterialKernelPatch.movingGaussianMatrices_fixed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
