import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients

/-! Exact zeroth-value invariance of the full normal coefficients and
of the chart tensors entering the moving physical Gaussian tables. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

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

section ValuePacket
variable {ord : lo≤hi} (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (v : ((M × Icc (0:ℝ) 1) × Torus (n/20))) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f v.1.1)

/-- The full finite operator in the chosen original normal output
basis. Its argument includes precisely the zeroth sphere readings. -/
def gaussianValuePacket (p : Parameter) : Old v.1.1 →L[ℝ] (Fin h → ℝ) :=
  let col := materialMarkColumn (f := f) ord radius B v p
  (packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap
    (originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2)).toContinuousLinearMap

local notation "VP" => gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
  (ord := ord) radius B v names basis

theorem gaussianValuePacket_fixed (p q : Parameter)
    (same : ∀ i,materialPairRead z (f := f) ord radius B v p i 0=materialPairRead z (f := f) ord radius B v q i 0) :
    VP p=VP q := by
  have eq := materialMarkColumn_residual_eq «D» raw z sf ds ord radius B v p q same
  unfold gaussianValuePacket
  rw [eq]

end ValuePacket

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

/-- At an actual mark each right polar reading has canonical normal
coordinates. The Gram inverse uses the complete measured and weak
operator at that same parameter. -/
def MaterialKernelPatch.gaussianNormalRead (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov) : Fin h → ℝ :=
  let s := MarkAt p x
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p
  NativeNormalCoefficients.coefficients R (originalPolarRow (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap

theorem MaterialKernelPatch.gaussianNormalRead_fixed
    (p q : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (hq : (q,x)∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov)
    (same : ∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) q i 0) :
    P.gaussianNormalRead p x hp names basis u v=P.gaussianNormalRead q x hq names basis u v := by
  unfold MaterialKernelPatch.gaussianNormalRead
  rw [gaussianValuePacket_fixed «D» raw z m ρ sf θ d ds ε δ C code radius B (μ x) names basis p q same]

/-- The transported left coordinate gives the same original tensor,
even if the two velocity readings differ. -/
theorem MaterialKernelPatch.gaussianTensor_fixed (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p p' : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (hp' : (p',x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (same : ∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) p' i 0)
    (Q : (AtCompression q a ha imm).ker) :
    P.heldTensor b (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hp)
      (P.varyingStressEquiv b q a ha p x hp imm Q).val =
    P.heldTensor b (MarkAt p' x) (P.within_support (materialRawDecode (n := n) p',x) hp')
      (P.varyingStressEquiv b q a ha p' x hp' imm Q).val := by
  let s := MarkAt p x
  let w := (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).symm Q
  have fr := (P.fixed_value_graph b width spray s imm p p' hp hp' same).2
  change P.heldTensor b s _ (P.registeredOrderedFrame b p s hp w) =
    P.heldTensor b s _ (P.registeredOrderedFrame b p' s hp' w)
  rw [fr]

theorem MaterialKernelPatch.gaussianValuePacket_onto (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p x hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) :
    Surjective (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p) := by
  let v := μ x
  let s := MarkAt p x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hp
  let k := sprayMark ord v
  let G := (Hold k).toLinearMap
  let col := materialMarkColumn (f := f) ord radius B v p
  let R := originalFourierResidual «D» raw z sf ds k.1 (fun l => (col l).toLinearMap) v.2
  have restrict : R.domRestrict G.ker=(MC radius B (materialRawDecode (n := n) p) k).toLinearMap := by
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using
      (electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code width radius B spray (materialRawDecode (n := n) p)
        (fun _ => k.2.2) k.1 v.2)
  apply packetStratumRows_onto names basis G R gonto
  intro y
  obtain ⟨Q,hQ⟩ := onto (P.normalCoord s imm y)
  refine ⟨P.heldCoord x hs ((P.formEquiv b s hs).symm Q),?_⟩
  rw [restrict]
  exact (P.normalCoord s imm).injective hQ

/-- Agreement with every appointed solution of the full transpose
equations applies to the existing, possibly transported, physical
normal frame as well. -/
theorem MaterialKernelPatch.gaussianNormalRead_unique (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p x hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov) (e : Fin h → ℝ) :
    let cot := P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hp)
    let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p
    (∀ Q,∑ j,e j*R Q j=originalPolarRow (μ x).1.1 (cot u) (cot v) Q) →
      P.gaussianNormalRead p x hp names basis u v=e := by
  intro cot R eq
  exact NativeNormalCoefficients.coefficients_unique R
    (P.gaussianValuePacket_onto b width spray p x hp imm onto gonto names basis)
    (originalPolarRow (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap e eq

end MaterialPatchProofs

#print axioms gaussianValuePacket_fixed
#print axioms MaterialKernelPatch.gaussianNormalRead_fixed
#print axioms MaterialKernelPatch.gaussianTensor_fixed
#print axioms MaterialKernelPatch.gaussianValuePacket_onto
#print axioms MaterialKernelPatch.gaussianNormalRead_unique

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
