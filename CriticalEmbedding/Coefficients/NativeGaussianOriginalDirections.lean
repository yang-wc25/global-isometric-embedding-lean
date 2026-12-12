import CriticalEmbedding.Coefficients.NativeGaussianUnitElection

/-! The winning physical Gaussian directions for every original nonzero stress. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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

private theorem gaussianUnitFactor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (metric : V →L[ℝ] V →L[ℝ] ℝ) (v : V) (hp : 0 < metric v v) :
    ∃ c > (0 : ℝ), metric (c • v) (c • v) = 1 := by
  let r := Real.sqrt (metric v v)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have square : r^2 = metric v v := Real.sq_sqrt hp.le
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,inv_pow,square,inv_mul_cancel₀ hp.ne']

private theorem gaussianPositiveOfScaled {s c x : ℝ} (hc : 0 < c)
    (positive : 0 < s * (c * x)) : 0 < s * x := by
  rw [mul_left_comm] at positive
  exact pos_of_mul_pos_right positive hc.le

-- The normalization is chosen before either sign, keeping the same parameter.
private theorem gaussianDirectionsOnRay {Y : Type*} (unit : Set Y)
    (scale : ℝ → Y) (direction : ℝ → Y → Prop) (y : Y)
    (normalize : ∃ c > (0 : ℝ), scale c ∈ unit)
    (atUnit : ∀ c, scale c ∈ unit → ∀ s : ℝ, s = 1 ∨ s = -1 → direction s (scale c))
    (pull : ∀ c > (0 : ℝ), ∀ s, direction s (scale c) → direction s y) :
    ∀ s : ℝ, s = 1 ∨ s = -1 → direction s y := by
  obtain ⟨c,hc,member⟩ := normalize
  exact fun s hs => pull c hc s (atUnit c member s hs)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open scoped Manifold

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "UnitMark" => (M × Icc (0 : ℝ) 1) × Angles
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Fin p → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "SF" => SymmetricSquare Model
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (Prod.fst (Prod.fst (μ x))))
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (Prod.fst (Prod.fst (μ x))))

local notation "Cot" x:arg => (TangentSpace IM x →L[ℝ] ℝ)
local notation "Pairs" => (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ)
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi}
  {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ} {sign : ℝ}

def scaleMarkedStress (c : ℝ) (y : Moving radius B) : Moving radius B :=
  ⟨(y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x) y.val.2.1.proj (c • y.val.2.1.snd),y.val.2.2)),
    (materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode (n := n) y.val.1)
      (y.val.2.1.proj,y.val.2.2)).smul_mem c y.property⟩

private theorem scaleMarkedStress_one (y : Moving radius B) : scaleMarkedStress 1 y=y := by
  apply Subtype.ext
  exact congrArg (fun T : Old y.val.2.1.proj =>
    (y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x) y.val.2.1.proj T,y.val.2.2)))
    (one_smul ℝ y.val.2.1.snd)

private theorem scaleMarkedStress_mul (c t : ℝ) (y : Moving radius B) :
    scaleMarkedStress c (scaleMarkedStress t y)=scaleMarkedStress (c*t) y := by
  apply Subtype.ext
  exact congrArg (fun T : Old y.val.2.1.proj =>
    (y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x) y.val.2.1.proj T,y.val.2.2)))
    (smul_smul c t y.val.2.1.snd)

theorem exists_unit_on_marked_ray (y : Moving radius B) (nz : y.val.2.1.snd≠0) :
    ∃ c>0,scaleMarkedStress c y∈UnitAt radius B := by
  exact gaussianUnitFactor (stressMetricCLM g y.val.2.1.proj) y.val.2.1.snd
    (stressMetricForm_pos g y.val.2.1.proj y.val.2.1.snd nz)

def gaussianCovectorCoordinates (x : M) (ξ : Cot x) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ξ.comp ((originalGaussianTangent b x).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The matrix pair is the full coordinate reading of the stated direction at the
specified physical stress ray. Both Schur tests use that direction and that raw parameter. -/
def GaussianDirectionChart (y : Moving radius B) (ξ : Cot y.val.2.1.proj) (pair : Pairs) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := (a,(P.rawRead (q,a)).2)
    let cmp := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F)
        (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
        let t := (w.1.val,w.2)
        let s' := (w.1.val.2,(P.rawRead (w.1.val.1,w.1.val.2)).2)
        let hs := P.within_support (materialRawDecode (n := n) w.1.val.1,w.1.val.2) w.1.property
        let W' := materialCubicHeld (P.cubicOperator b s')
        let C' := P.cubicCompression b w.1.val.1 s' hs imm
        t∈prog.region ∧ (∃ c>0,P.movingStressMarkMap b q a ha imm w=scaleMarkedStress c y) ∧
          HEq ξ (P.cotangentReindex s' hs (prog.u j t)) ∧
          pair=prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j ∧
          finrank ℝ (rightAt W' C' (prog.u j t))=96 ∧
          Surjective (intrinsicTerminalSchur W' (plane⊓(originalMaterialPivot pivot).read.ker) C' (prog.u j t)) ∧
          Surjective (intrinsicTerminalSchur W' (Submodule.span ℝ (Set.range (P.cubicBeta s'))) C' (prog.u j t))

local notation "Chart" y:arg ξ:arg pair:arg => GaussianDirectionChart (b := b) (q := q) (imm := imm) (sign := sign)
  (ord := ord) y ξ pair

/-- The linear part is the actual signed covector in the chart used for its position and
velocity columns. Its quadratic square is evaluated against the original, unscaled tensor. -/
def SignedGaussianDirection (y : Moving radius B) : Prop :=
  ∃ (ξ : Cot y.val.2.1.proj) (pair : Pairs),
    let X := columnsOfRealImag (pair.1 0) (pair.1 1)
    let A := columnsOfRealImag (pair.2 0) (pair.2 1)
    0<sign*originalSquare (I := IM) y.val.2.1.proj ξ y.val.2.1.snd ∧ Chart y ξ pair ∧
      9≤((phaseRowGram X A).map Complex.re).rank ∧
      (∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun k => physicalReadingForms X A k v)) ∧
      HasMarkedPhysicalPhase (physicalPairMap pair.1) (physicalPairMap pair.2)
        (Pi.single 0 1) (Pi.single 1 1) (gaussianCovectorCoordinates b y.val.2.1.proj ξ)

local notation "Signed" y:arg => SignedGaussianDirection (b := b) (q := q) (imm := imm) (sign := sign) (ord := ord) y

theorem OriginalGaussianUnitAt.physical_direction {y : Moving radius B}
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q sign y) : Signed y := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,member,rfl,j,schur,reg,rank,ind,phase⟩ := success
  let s := (w.1.val.2,(P.rawRead (w.1.val.1,w.1.val.2)).2)
  let hs := P.within_support (materialRawDecode (n := n) w.1.val.1,w.1.val.2) w.1.property
  let t := (w.1.val,w.2)
  let ξ := P.cotangentReindex s hs (prog.u j t)
  let y := P.movingStressMarkMap b q a ha imm w
  have hj := (prog.physical t member).choose_spec.1.2.2 j
  refine ⟨ξ,prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j,hj.2.2.1,?_,rank,ind,
    phase (gaussianCovectorCoordinates b y.val.2.1.proj ξ)⟩
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,⟨1,one_pos,(scaleMarkedStress_one y).symm⟩,
    HEq.rfl,rfl,hj.2.2.2.1,schur,reg⟩

theorem SignedGaussianDirection.of_positive_scale (y : Moving radius B) {c : ℝ} (hc : 0<c)
    (scaled : Signed (scaleMarkedStress c y)) : Signed y := by
  obtain ⟨ξ,pair,positive,chart,rank,ind,phase⟩ := scaled
  change 0<sign*originalSquare (I := IM) y.val.2.1.proj ξ (c • y.val.2.1.snd) at positive
  rw [map_smul,smul_eq_mul] at positive
  have original := gaussianPositiveOfScaled hc positive
  refine ⟨ξ,pair,original,?_,rank,ind,phase⟩
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,⟨c',hc',hit⟩,rest⟩ := chart
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,
    ⟨c'*c,mul_pos hc' hc,hit.trans (scaleMarkedStress_mul c' c y)⟩,rest⟩

/-- Positive rescaling allows one common rotation to handle all nonzero tensors. -/
theorem gaussian_directions_of_unit_election (p : Parameter)
    (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ s : ℝ,s=1 ∨ s= -1 →
      OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q s y)
    (y : Moving radius B) (hp : y.val.1=p) (nz : y.val.2.1.snd≠0) :
    ∀ s : ℝ,s=1 ∨ s= -1 → SignedGaussianDirection (b := b) (q := q) (imm := imm) (sign := s) (ord := ord) y := by
  refine gaussianDirectionsOnRay (UnitAt radius B) (fun c => scaleMarkedStress c y)
    (fun s w => SignedGaussianDirection (b := b) (q := q) (imm := imm) (sign := s) (ord := ord) w)
    y (exists_unit_on_marked_ray g y nz) ?_ ?_
  · intro c member s hs
    exact OriginalGaussianUnitAt.physical_direction b (success (scaleMarkedStress c y) member hp s hs)
  · intro c hc s scaled
    exact SignedGaussianDirection.of_positive_scale b y hc scaled

#print axioms gaussianUnitFactor
#print axioms gaussianPositiveOfScaled
#print axioms gaussianDirectionsOnRay
#print axioms scaleMarkedStress_one
#print axioms scaleMarkedStress_mul
#print axioms scaleMarkedStress
#print axioms exists_unit_on_marked_ray
#print axioms gaussianCovectorCoordinates
#print axioms GaussianDirectionChart
#print axioms SignedGaussianDirection
#print axioms OriginalGaussianUnitAt.physical_direction
#print axioms SignedGaussianDirection.of_positive_scale
#print axioms gaussian_directions_of_unit_election

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
