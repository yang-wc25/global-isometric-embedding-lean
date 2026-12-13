import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeMovingSchurReadings
import CriticalEmbedding.Coefficients.NativePencilOpening
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase

/-! Physical angular derivatives and Gaussian readings on the ordinary
opening of one selected high group. The raw parameter, original
compression and tangent basis remain fixed along the angular opening. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section LinearSpeeds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {h : ℕ}

/-- Differentiating the measured output with fixed angular speed
preserves its linear dependence on both the stress and the output
coefficient vector. The derivative on individual output rows suffices. -/
private theorem packetDerivativeReads (curve : ℝ → V →ₗ[ℝ] (Fin h → ℝ))
    (read : V → (Fin h → ℝ) → ℝ)
    (hd : ∀ Q e,HasDerivAt (fun t => ∑ i,e i*curve t Q i) (read Q e) 0) :
    ∃ speed : V →L[ℝ] (Fin h → ℝ),∀ Q e,read Q e=∑ i,e i*speed Q i := by
  classical
  let val (Q : V) (i : Fin h) := read Q (Pi.single i 1)
  have single (Q : V) (i : Fin h) : HasDerivAt (fun t => curve t Q i) (val Q i) 0 := by
    simpa [val,Pi.single_apply] using hd Q (Pi.single i 1)
  let speed : V →ₗ[ℝ] (Fin h → ℝ) := {
    toFun := val
    map_add' := by
      intro Q S
      funext i
      apply (single (Q+S) i).unique
      simp only [map_add, Pi.add_apply]
      exact (single Q i).add (single S i)
    map_smul' := by
      intro c Q
      funext i
      apply (single (c • Q) i).unique
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      exact (single Q i).const_mul c }
  refine ⟨speed.toContinuousLinearMap,?_⟩
  intro Q e
  exact (hd Q e).unique (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (single Q i).const_mul (e i)))

end LinearSpeeds

private def openingPost {X Y Z T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (h : Z →L[ℝ] T) (A : X →L[ℝ] Y →L[ℝ] Z) :
    X →L[ℝ] Y →L[ℝ] T := (ContinuousLinearMap.compL ℝ Y Z T h).comp A

private def openingPolarCore {X U S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (cot : X ≃ₗ[ℝ] U) (B : S →ₗ[ℝ] LinearMap.BilinForm ℝ U) :
    X →L[ℝ] X →L[ℝ] S →L[ℝ] ℝ :=
  let lift := (LinearMap.toContinuousLinearMap :
    (S →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (S →L[ℝ] ℝ)).toLinearMap
  let read (u : X) := ((lift.comp ((B.flip (cot u)).flip)).comp cot.toLinearMap).toContinuousLinearMap
  LinearMap.toContinuousLinearMap {
    toFun := read
    map_add' := by
      intro u v
      ext r Q
      change B Q (cot (u+v)) (cot r)=B Q (cot u) (cot r)+B Q (cot v) (cot r)
      rw [map_add,map_add,LinearMap.add_apply]
    map_smul' := by
      intro c u
      ext r Q
      change B Q (cot (c • u)) (cot r)=c*(B Q (cot u) (cot r))
      rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] }

private theorem openingEntryCore {A Y S : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {n h : ℕ} (left : Y →L[ℝ] S) (pol : A →L[ℝ] A →L[ℝ] S →L[ℝ] ℝ)
    (row : Fin n → A) (inverse : (S →L[ℝ] ℝ) →L[ℝ] (Fin h → ℝ))
    (speed : Fin n → S →L[ℝ] (Fin h → ℝ)) :
    ∃ (X : Fin n → A →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      ∀ i u v l, X i v l=pol (row i) v (left l) ∧
        V i u v l=∑ j,inverse (pol u v) j*speed i (left l) j := by
  let X (i : Fin n) := ((ContinuousLinearMap.compL ℝ Y S ℝ).flip left).comp (pol (row i))
  let coeff (j : Fin h) := openingPost ((ContinuousLinearMap.proj j).comp inverse) pol
  let entry (i : Fin n) (j : Fin h) : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp ((speed i).comp left)
  let V (i : Fin n) := ∑ j : Fin h,openingPost ((ContinuousLinearMap.id ℝ ℝ).smulRight (entry i j)) (coeff j)
  refine ⟨X,V,?_⟩

  intro i u v l
  refine ⟨rfl,?_⟩
  simp only [V,ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => rfl

section OrdinaryTables
open scoped Matrix.Norms.Elementwise

/-- Smoothness of a pair of physical row matrices along an angular
opening, in the original tangent and normal bases at the fixed material
mark. The basis may be chosen independently on every other fiber. -/
theorem smooth_ordinary_gaussian_tables {A Y T : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
    (X : «ι» → A →L[ℝ] Y →L[ℝ] ℝ) (V : «ι» → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ)
    {at₀ : T} (u : T → A) (v : T → Fin 2 → A) (l : T → Fin 2 → Y) (smoothU : ContDiffAt ℝ ∞ u at₀)
    (smoothV : ∀ i,ContDiffAt ℝ ∞ (fun t => v t i) at₀) (smoothL : ∀ i,ContDiffAt ℝ ∞ (fun t => l t i) at₀) :
    (∀ ν,ContDiffAt ℝ ∞ (fun t => (fun i j => X i (v t ν) (l t j) : Matrix «ι» (Fin 2) ℝ)) at₀) ∧
      ∀ ν,ContDiffAt ℝ ∞ (fun t => (fun i j => V i (u t) (v t ν) (l t j) : Matrix «ι» (Fin 2) ℝ)) at₀ := by
  constructor
  · intro ν
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    have hX : ContDiffAt ℝ ∞ (fun t => X i (v t ν)) at₀ :=
      (X i).contDiff.contDiffAt.comp (f := fun t => v t ν) at₀ (smoothV ν)
    exact hX.clm_apply (smoothL j)
  · intro ν
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    letI : SeminormedAddCommGroup (StrongDual ℝ Y) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Y) (F := ℝ)
    letI : NormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : SeminormedAddCommGroup (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    letI : NormedSpace ℝ (A →L[ℝ] Y →L[ℝ] ℝ) :=
      ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := A) (F := StrongDual ℝ Y)
    have hV : ContDiff ℝ ∞ (V i) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := A) (F := A →L[ℝ] Y →L[ℝ] ℝ) (V i)
    have hu : ContDiffAt ℝ ∞ (fun t => V i (u t)) at₀ :=
      hV.contDiffAt.comp (f := u) at₀ smoothU
    exact (hu.clm_apply (smoothV ν)).clm_apply (smoothL j)

end OrdinaryTables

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

open scoped MeasureTheory Matrix.Norms.Elementwise

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open scoped Manifold

local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n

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

private theorem ordinaryPolarTangentRead (x : M) (Q : Old x) (η ξ : TangentSpace IM x →L[ℝ] ℝ) :
    ξ (gaussianPolarTangent x Q η) = packetPolarRow x ξ η Q := by
  let A := (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) ξ.toLinearMap

section MaterialPatchProofs
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))

local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

include P in
/-- One actual angular speed operator per original tangent direction.
It uses both the paid and the weak part of the packet. -/
private theorem MaterialKernelPatch.openingSpeeds
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (p : Parameter) (x : ChartSpace) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let v := μ x
    let col := gaussianValueColumn (n := n) (f := f) ord radius B v p
    ∃ speed : Fin n → (Old v.1.1 →L[ℝ] (Fin h → ℝ)),∀ i Q e,
      physicalFastCovector «D» raw z sf d ds δ C code v.1.1 Q v.2 col names normal e (basis i)=
        ∑ k,e k*speed i Q k := by
  intro v col
  let k := sprayMark ord v
  let rate := fun i => mvfderiv IM (masterSlowMap (n := n) (pos := pos) axis raw) v.1.1 (basis i)
  let curve (i : Fin n) (t : ℝ) :=
    let ang := torusLine (n := n) v.2 (rate i) t
    packetStratumRows names normal (Hold (v.1.1,ang,k.2.2)).toLinearMap
      (originalFourierResidual (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) ang)
  have each (i : Fin n) :=
    packetDerivativeReads (V := Old v.1.1) (h := h) (curve i)
      (fun Q e => physicalFastCovector «D» raw z sf d ds δ C code v.1.1 Q v.2 col names normal e (basis i))
      (fun Q e => physicalFastCovector_hasDerivAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (W := Nrm v.1.1) «D» raw z m ρ sf θ d ds ε δ C code hf ord v.1.1 k.2.2
        (basis i) v.2 Q col names normal e)
  choose speed reads using each
  exact ⟨speed,reads⟩

/-- Package the original stress polar row as a continuous bilinear map
of the two original chart covectors. All spaces in this statement are
fibers at a single true material point. -/
private def MaterialKernelPatch.openingPolar (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) :
    Cov →L[ℝ] Cov →L[ℝ] Old (μ x).1.1 →L[ℝ] ℝ :=
  let cot := P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx)
  openingPolarCore cot (HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1))

private theorem MaterialKernelPatch.openingPolar_apply (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (u v : Cov) (Q : Old (μ x).1.1) :
    P.openingPolar p x hx u v Q=packetPolarRow (n := n) (M := M) (μ x).1.1
      (P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) u)
      (P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) v) Q := rfl

/-- On each fixed physical fiber every position entry is bilinear in
the nominated direction and stress. Every velocity entry is trilinear
in the angular covector, the nominated direction and the same stress.
The normal coefficient is recomputed at each angular covector. -/
theorem MaterialKernelPatch.opening_gaussian_entries
    (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let s := (x,(P.rawRead (p,x)).2)
    let C' := P.cubicCompression b p s (P.within_support (materialRawDecode (n := n) p,x) hx) imm
    let W' := (materialCubicHeld (P.cubicOperator b s))
    let Y := CubicKernelCoordinates (Module.Dual ℝ C'.ker)
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode (n := n) p,x) hx)
    let native := P.intrinsicStressAtMark b p x hx imm
    let read := originalOpeningRiesz W' C'
    let k := μ x
    let col := gaussianValueColumn (n := n) (f := f) ord radius B k p
    ∃ (X : Fin n → Cov →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → Cov →L[ℝ] Cov →L[ℝ] Y →L[ℝ] ℝ),
      ∀ (i : Fin n) (u v : Cov) (l : Y),
        let Q := (native (read.symm l)).val
        X i v l=basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 Q (cot v)) ∧
        V i u v l=physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2 col names normal
          (P.gaussianNormalRead p x hx names normal u v) (basis i) := by
  classical
  intro s C' W' Y cot native read k col
  let place := sprayMark ord k
  let K := NativeKer radius B (materialRawDecode (n := n) p) place
  let left := (K.subtype.comp (native.toLinearMap.comp read.symm.toLinearMap)).toContinuousLinearMap
  let pol := P.openingPolar p x hx
  let proj (i : Fin n) := (basis.coord i).toContinuousLinearMap
  let row (i : Fin n) := cot.symm (proj i)
  let packet := gaussianValuePacket (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f)
    «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B k names normal p
  let inverse := NativeNormalCoefficients.coefficients packet
  have speeds := P.openingSpeeds hf p x names normal basis
  have table := openingEntryCore (A := Cov) (Y := Y) (S := Old k.1.1)
    left pol row inverse speeds.choose
  refine ⟨table.choose,table.choose_spec.choose,?_⟩
  intro i u v l Q
  have entries := table.choose_spec.choose_spec i u v l
  refine ⟨entries.1.trans ?_,entries.2.trans ?_⟩
  · have entry := P.openingPolar_apply p x hx (row i) v (left l)
    have reduce := congrArg (fun ξ => packetPolarRow (n := n) (M := M) k.1.1 ξ (cot v) (left l))
      (cot.apply_symm_apply (proj i))
    exact entry.trans (reduce.trans (ordinaryPolarTangentRead k.1.1 (left l) (cot v) (proj i)).symm)
  · exact (speeds.choose_spec i (left l) (P.gaussianNormalRead p x hx names normal u v)).symm

end MaterialPatchProofs

#print axioms smooth_ordinary_gaussian_tables
#print axioms MaterialKernelPatch.opening_gaussian_entries

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
