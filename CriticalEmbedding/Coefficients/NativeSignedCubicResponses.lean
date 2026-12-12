import CriticalEmbedding.Coefficients.NativeSignedWeakReaders
import CriticalEmbedding.SignedPencils.P04.CubicSphereSubmersion

/-! The two-value derivative of the actual global normal rotation, with
all signed cubic readings imposed on a single raw parameter. -/

noncomputable section
set_option maxRecDepth 8192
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

private theorem decoded_regular_at {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (H : Y → Z) (decode : X ≃L[ℝ] Y) (q : X)
    (read : X → Z) (ident : read = H ∘ decode)
    (regular : HasFDerivAt H (fderiv ℝ H (decode q)) (decode q) ∧ Surjective (fderiv ℝ H (decode q))) :
    HasFDerivAt read (fderiv ℝ read q) q ∧ Surjective (fderiv ℝ read q) := by
  have hd : HasFDerivAt (H ∘ decode) ((fderiv ℝ H (decode q)).comp decode.toContinuousLinearMap) q :=
    regular.1.comp q decode.toContinuousLinearMap.hasFDerivAt
  rw [ident,hd.fderiv]
  exact ⟨hd,regular.2.comp decode.surjective⟩

private def selectPair {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {J : Type*} [Fintype J]
    (j : Fin 2) : (J → Fin 2 → Y) →L[ℝ] (J → Y) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj j : (Fin 2 → Y) →L[ℝ] Y).comp
      (ContinuousLinearMap.proj i : (J → Fin 2 → Y) →L[ℝ] (Fin 2 → Y))

private theorem pair_response_derivative {X Y Z J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype J]
    (H : X → J → Fin 2 → Y) (q : X)
    (regular : HasFDerivAt H (fderiv ℝ H q) q ∧ Surjective (fderiv ℝ H q))
    (T : (J → Y) →L[ℝ] Z) (onto : Surjective T) :
    let observe := fun p => ((fun i => H p i 0),T (fun i => H p i 1))
    HasFDerivAt observe (fderiv ℝ observe q) q ∧ Surjective (fderiv ℝ observe q) := by
  intro observe
  let L := (selectPair (Y := Y) (J := J) 0).prod (T.comp (selectPair 1))
  have lift : Surjective L := by
    rintro ⟨value,target⟩
    obtain ⟨w,hw⟩ := onto target
    refine ⟨fun i => ![value i,w i],?_⟩
    change (value,T w)=(value,target)
    rw [hw]
  have hd : HasFDerivAt observe (L.comp (fderiv ℝ H q)) q :=
    L.hasFDerivAt.comp q regular.1
  rw [hd.fderiv]
  exact ⟨hd,lift.comp regular.2⟩

/-- A raw ball pulls back to one open window for every registered point. -/
private theorem decoded_response_window {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (decode : X ≃L[ℝ] Y) {a : ℝ} (ha : 0 < a) (regular : X → Prop)
    (onBall : ∀ q, decode q ∈ Metric.ball (0:Y) a → regular q) :
    ∃ U : Set X, IsOpen U ∧ 0 ∈ U ∧ ∀ q ∈ U, regular q := by
  refine ⟨decode ⁻¹' Metric.ball 0 a, Metric.isOpen_ball.preimage decode.continuous, ?_, onBall⟩
  change decode 0 ∈ Metric.ball 0 a
  rw [map_zero]
  exact Metric.mem_ball_self ha

open CriticalEmbedding.SignedPencils.P04 in
private theorem masked_pair_derivative {X E Y J G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype J] [Fintype G]
    (H : X → J → Fin 2 → E) (q : X)
    (regular : HasFDerivAt H (fderiv ℝ H q) q ∧ Surjective (fderiv ℝ H q))
    (Λ : G × Fin 2 → Module.Dual ℝ E) (weak : LinearIndependent ℝ Λ)
    (col : G → J → Y) (span : ∀ i, Submodule.span ℝ (Set.range (col i)) = ⊤) :
    let observe := fun p => ((fun i => H p i 0),maskedCubicReadings Λ col (fun i => H p i 1))
    HasFDerivAt observe (fderiv ℝ observe q) q ∧ Surjective (fderiv ℝ observe q) :=
  pair_response_derivative H q regular (maskedCubicReadings Λ col)
    (maskedCubicReadings_surjective Λ weak col span)

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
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


open SignedPencils.P04
open scoped Matrix.Norms.Elementwise

local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd y))) : M×ℝ)
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)

def materialPairRead (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (v : UnitMark) (q : Parameter) (i : Label) (j : Fin 2) : Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto ((Ωat B radius ord) (materialRawDecode q) v.1 i (sprayTwoReads z v i j))

def MaterialPairRegular (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Parameter) : Prop :=
  ∀ v : UnitMark,let H := materialPairRead z (f := f) ord radius B v
    HasFDerivAt H (fderiv ℝ H q) q ∧ Surjective (fderiv ℝ H q)

/-- This open neighborhood precedes any subsequent signed election.
Its derivative is on the original joint rotation, in the actual
normal space at every marked point. -/
theorem materialPairRegular_near (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B) :
    ∃ U : Set Parameter,IsOpen U ∧ 0∈U ∧ ∀ q∈U,MaterialPairRegular z (f := f) ord radius B q := by
  obtain ⟨norm,_,_,_,a,ha,all⟩ := spray
  let decode := materialRawDecode (n := n)
  refine decoded_response_window decode ha (MaterialPairRegular z (f := f) ord radius B) ?_
  intro q hq v
  let H := fun (p : Raw) (i : Label) (j : Fin 2) =>
    ((Ωat B radius ord) p v.1 i).codRestrict (Nrm v.1.1) (norm p v.1 i) (sprayTwoReads z v i j)
  have one : materialPairRead z (f := f) ord radius B v=H ∘ decode := by
    funext p i j
    exact (Nrm v.1.1).orthogonalProjectionOnto_mem_subspace_eq_self (H (decode p) i j)
  exact decoded_regular_at H decode q _ one (all (decode q) hq v).2.2

/-- Any additional original election on arbitrary neighborhoods of
zero can carry the exact two-read derivative on its chosen candidate. -/
theorem choose_with_materialPairRegular (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (keep : Parameter → Prop) (choose : ∀ U : Set Parameter,IsOpen U → 0∈U → ∃ q∈U,keep q)
    (V : Set Parameter) (opened : IsOpen V) (origin : 0∈V) :
    ∃ q∈V,keep q ∧ MaterialPairRegular z (f := f) ord radius B q := by
  obtain ⟨U,op,zero,regular⟩ := materialPairRegular_near «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
  obtain ⟨q,hq,k⟩ := choose (V∩U) (opened.inter op) ⟨origin,zero⟩
  exact ⟨q,hq.1,k,regular q hq.2⟩

section MaterialPatchProofs

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Vel" => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd P.center)))))
local notation "Forms" s:arg => materialCubicHeld (P.cubicOperator b s)
local notation "LeftPlane" => Fin 96
local notation "Table" => (Fin 2 → Matrix (Fin 96) (Fin 96) ℝ)
local notation "C₀" q:arg s:arg hs:arg inj:arg => P.cubicCompression b q s hs inj

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Fix the elected group bases, material stress and physical lifts at
the marked value. All real cubic tables can be prescribed by one
variation of the original raw array, while every first reading is
stationary. The first-reading component is in fact arbitrary. -/
theorem MaterialKernelPatch.signed_cubic_raw_derivative
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : ChartSpace × Vel)
    (hs : s.1∈P.support) (regular : MaterialPairRegular z (f := f) ord radius B q)
    (onto : Surjective (C₀ q s hs imm)) (τ : (C₀ q s hs imm).ker) (sign : ℝ) (S : Set Cov) {N : ℕ}
    (g : Fin N → SignedGroupMark (Forms s) (C₀ q s hs imm) τ sign S (P.cubicBeta s) (P.cubicMask s) 96)
    (free : LinearIndependent ℝ (fun i : Fin N × Fin 2 => (g i.1).reading onto i.2)) :
    let v := μ s.1
    let H := materialPairRead z (f := f) ord radius B v
    let Λ := fun i : Fin N × Fin 2 => P.physicalWeakReading b q s hs imm onto (g i.1).u ((g i.1).rightPair i.2)
    let col := fun i j => P.cubicMask s j • markedCubicColumn
      (fun k => kernelForm (Forms s) (C₀ q s hs imm) ((g i).leftVector k))
      (fun ν => ((g i).rightPair ν : Cov)) (P.cubicBeta s j)
    let observe := fun p => ((fun i : Label => H p i 0),
      maskedCubicReadings Λ col (fun i : Label => H p i 1))
    HasFDerivAt observe (fderiv ℝ observe q) q ∧ Surjective (fderiv ℝ observe q) := by
  intro v H Λ col observe
  exact masked_pair_derivative H q (regular v) Λ
    (P.physicalWeakReading_independent b q s hs imm onto
      (fun i : Fin N × Fin 2 => (g i.1).u) (fun i => (g i.1).rightPair i.2) free)
    col (fun i => (g i).cubic)

end MaterialPatchProofs
#print axioms materialPairRegular_near
#print axioms choose_with_materialPairRegular
#print axioms MaterialKernelPatch.signed_cubic_raw_derivative

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
