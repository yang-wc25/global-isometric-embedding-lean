import CriticalEmbedding.Coefficients.NativeOriginalOrdinaryOpening
import CriticalEmbedding.Coefficients.NativeGaussianOriginalDirections
import CriticalEmbedding.SignedPencils.P04.OpenedMaterialPhase

/-! Physical angular derivatives and Gaussian readings on the ordinary
opening of one selected high group. The raw parameter, original
compression and tangent basis remain fixed along the angular opening. -/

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => ((P).compression (P).center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation "AtMark" t:arg => sprayMark ord (μ t)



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
      simpa only [map_add,Pi.add_apply] using (single Q i).add (single S i)
    map_smul' := by
      intro c Q
      funext i
      apply (single (c • Q) i).unique
      simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using (single Q i).const_mul c }
  refine ⟨speed.toContinuousLinearMap,?_⟩
  intro Q e
  exact (hd Q e).unique (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (single Q i).const_mul (e i)))

end LinearSpeeds

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

include P in
/-- One actual angular speed operator per original tangent direction.
It uses both the paid and the weak part of the packet. -/
private theorem MaterialKernelPatch.openingSpeeds
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (p : Parameter) (x : ChartSpace) {h r : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let v := μ x
    let col := materialMarkColumn (f := f) ord radius B v p
    ∃ speed : Fin n → (Old v.1.1 →L[ℝ] (Fin h → ℝ)),∀ i Q e,
      physicalFastCovector «D» raw z sf d ds δ C code v.1.1 Q v.2 col names normal e (basis i)=
        ∑ k,e k*speed i Q k := by
  intro v col
  let k := sprayMark ord v
  let rate := fun i => mvfderiv IM (masterSlowMap axis raw) v.1.1 (basis i)
  let curve (i : Fin n) (t : ℝ) :=
    let ang := torusLine v.2 (rate i) t
    packetStratumRows names normal (Hold (v.1.1,ang,k.2.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) ang)
  have each (i : Fin n) :=
    packetDerivativeReads (curve i)
      (fun Q e => physicalFastCovector «D» raw z sf d ds δ C code v.1.1 Q v.2 col names normal e (basis i))
      (fun Q e => physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord v.1.1 k.2.2
        (basis i) v.2 Q col names normal e)
  choose speed reads using each
  exact ⟨speed,reads⟩

/-- Package the original stress polar row as a continuous bilinear map
of the two original chart covectors. All spaces in this statement are
fibers at a single true material point. -/
private def MaterialKernelPatch.openingPolar (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) :
    Cov →L[ℝ] Cov →L[ℝ] Old (μ x).1.1 →L[ℝ] ℝ :=
  let cot := P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode p,x) hx)
  let B := HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M (μ x).1.1)
  let lift : (Old (μ x).1.1 →ₗ[ℝ] ℝ) →ₗ[ℝ] (Old (μ x).1.1 →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap.toLinearMap
  let read (u : Cov) := ((lift.comp ((B.flip (cot u)).flip)).comp cot.toLinearMap).toContinuousLinearMap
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

private theorem MaterialKernelPatch.openingPolar_apply (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (u v : Cov) (Q : Old (μ x).1.1) :
    P.openingPolar p x hx u v Q=originalPolarRow (μ x).1.1
      (P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode p,x) hx) u)
      (P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode p,x) hx) v) Q := rfl

private def openingPost {X Y Z T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (h : Z →L[ℝ] T) (A : X →L[ℝ] Y →L[ℝ] Z) :
    X →L[ℝ] Y →L[ℝ] T := (ContinuousLinearMap.compL ℝ Y Z T h).comp A

variable {b P}

/-- On each fixed physical fiber every position entry is bilinear in
the nominated direction and stress. Every velocity entry is trilinear
in the angular covector, the nominated direction and the same stress.
The normal coefficient is recomputed at each angular covector. -/
theorem MaterialKernelPatch.opening_gaussian_entries
    (P : Patch ord radius B μ) (b : Basis (Fin n) ℝ Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let s := MarkAt p x
    let C' := AtCompression p x hx imm
    let W' := Forms b P s
    let Y := CubicKernelCoordinates (Module.Dual ℝ C'.ker)
    let cot := P.cotangentReindex s (P.within_support (materialRawDecode p,x) hx)
    let native := P.nativeStressAtMark b p x hx imm
    let read := originalOpeningRiesz W' C'
    let k := μ x
    let col := materialMarkColumn (f := f) ord radius B k p
    ∃ (X : Fin n → Cov →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → Cov →L[ℝ] Cov →L[ℝ] Y →L[ℝ] ℝ),
      ∀ (i : Fin n) (u v : Cov) (l : Y),
        let Q := (native (read.symm l)).val
        X i v l=basis.coord i (originalStressTangent k.1.1 Q (cot v)) ∧
        V i u v l=physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2 col names normal
          (P.gaussianNormalRead p x hx names normal u v) (basis i) := by
  classical
  intro s C' W' Y cot native read k col
  let place := sprayMark ord k
  let K := NativeKer radius B (materialRawDecode p) place
  let left := (K.subtype.comp (native.toLinearMap.comp read.symm.toLinearMap)).toContinuousLinearMap
  let pol := P.openingPolar p x hx
  let proj (i : Fin n) := (basis.coord i).toContinuousLinearMap
  let row (i : Fin n) := cot.symm (proj i)
  let X (i : Fin n) := ((ContinuousLinearMap.compL ℝ Y (Old k.1.1) ℝ).flip left).comp (pol (row i))
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B k names normal p
  let inverse := NativeNormalCoefficients.coefficients packet
  let coeff (j : Fin h) := openingPost ((ContinuousLinearMap.proj j).comp inverse) pol
  obtain ⟨speed,readSpeed⟩ := P.openingSpeeds hf p x names normal basis
  let entry (i : Fin n) (j : Fin h) : Y →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp ((speed i).comp left)
  let V (i : Fin n) := ∑ j : Fin h,openingPost ((ContinuousLinearMap.id ℝ ℝ).smulRight (entry i j)) (coeff j)
  refine ⟨X,V,?_⟩
  intro i u v l Q
  constructor
  · change P.openingPolar p x hx (row i) v Q=proj i (originalStressTangent k.1.1 Q (cot v))
    rw [P.openingPolar_apply,show cot (row i)=proj i from cot.apply_symm_apply _]
    exact (originalStressTangent_read k.1.1 Q (cot v) (proj i)).symm
  · rw [readSpeed i Q (P.gaussianNormalRead p x hx names normal u v)]
    simp only [V,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => rfl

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

end MaterialPatchProofs

#print axioms MaterialKernelPatch.opening_gaussian_entries
#print axioms smooth_ordinary_gaussian_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
