import CriticalEmbedding.Coefficients.NativeGaussianMaterialElection

/-! The winning physical Gaussian directions for every original nonzero stress. -/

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

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z D.name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld D raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow D raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Moving" radius B => MovingOriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius B => movingUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "S" P p a => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P p a ha imm => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P s => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P s => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

def originalGaussianBasis (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : M) :
    CriticalEmbedding.E (n-1) ≃ₗᵢ[ℝ] Nrm x :=
  ((stdOrthonormalBasis ℝ (Nrm x)).reindex (finCongr
    (referenceHorizontalNormal_finrank (I := IM) f (by simp [CriticalEmbedding.E]) x (imm x)))).repr.symm

def originalGaussianTangent (x : M) : Basis (Fin n) ℝ (TangentSpace IM x) :=
  b.map (chart_tangent_equiv (mem_extChartAt_source (I := IM) x)).choose.symm.toLinearEquiv

local notation "Names" => completeOutputOrder D.beforePulse (n-1)
local notation "NB" imm μ => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ => (fun x => originalGaussianTangent b (μ x).1.1)


local notation "Cot" x:arg => (TangentSpace IM x →L[ℝ] ℝ)
local notation "Pairs" => (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ)
variable {D raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q : Parameter} {sign : ℝ}

def scaleMarkedStress (c : ℝ) (y : Moving radius B) : Moving radius B :=
  ⟨(y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x) y.val.2.1.proj (c • y.val.2.1.snd),y.val.2.2)),
    (materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode y.val.1)
      (y.val.2.1.proj,y.val.2.2)).smul_mem c y.property⟩

private theorem scaleMarkedStress_one (y : Moving radius B) : scaleMarkedStress 1 y=y := by
  obtain ⟨⟨p,⟨⟨x,T⟩,angle,pulse⟩⟩,mem⟩ := y
  apply Subtype.ext
  simp only [scaleMarkedStress,one_smul]

private theorem scaleMarkedStress_mul (c t : ℝ) (y : Moving radius B) :
    scaleMarkedStress c (scaleMarkedStress t y)=scaleMarkedStress (c*t) y := by
  apply Subtype.ext
  simp only [scaleMarkedStress,smul_smul]

theorem exists_unit_on_marked_ray (y : Moving radius B) (nz : y.val.2.1.snd≠0) :
    ∃ c>0,scaleMarkedStress c y∈UnitAt radius B := by
  let E := stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd
  have hp : 0<E := by apply stressMetricForm_pos; exact nz
  let r := Real.sqrt E
  have hr : 0<r := Real.sqrt_pos.2 hp
  have power : r^2=E := Real.sq_sqrt hp.le
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  change stressMetricCLM g y.val.2.1.proj (r⁻¹ • y.val.2.1.snd) (r⁻¹ • y.val.2.1.snd)=1
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change r⁻¹*(r⁻¹*E)=1
  rw [←power]
  field_simp [ne_of_gt hr]

def gaussianCovectorCoordinates (x : M) (ξ : Cot x) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ξ.comp ((originalGaussianTangent b x).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The matrix pair is the full coordinate reading of the stated direction at the
specified physical stress ray. Both Schur tests use that direction and that raw parameter. -/
def GaussianDirectionChart (y : Moving radius B) (ξ : Cot y.val.2.1.proj) (pair : Pairs) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F)
        (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
        let t := (w.1.val,w.2)
        let s' := S P w.1.val.1 w.1.val.2
        let hs := P.within_support (materialRawDecode w.1.val.1,w.1.val.2) w.1.property
        let W' := Forms P s'
        let C' := Cmp P w.1.val.1 w.1.val.2 w.1.property imm
        t∈prog.region ∧ (∃ c>0,P.movingStressMarkMap b q a ha imm w=scaleMarkedStress c y) ∧
          HEq ξ (P.cotangentReindex s' hs (prog.u j t)) ∧
          pair=prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j ∧
          finrank ℝ (rightAt W' C' (prog.u j t))=96 ∧
          Surjective (intrinsicTerminalSchur W' (plane⊓(originalMaterialPivot pivot).read.ker) C' (prog.u j t)) ∧
          Surjective (intrinsicTerminalSchur W' (Register P s') C' (prog.u j t))

local notation "Chart" y ξ pair => GaussianDirectionChart (b := b) (q := q) (imm := imm) (sign := sign)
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

local notation "Signed" y => SignedGaussianDirection (b := b) (q := q) (imm := imm) (sign := sign) (ord := ord) y

theorem OriginalGaussianUnitAt.physical_direction {y : Moving radius B}
    (success : OriginalGaussianUnitAt b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q sign y) : Signed y := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,member,rfl,j,schur,reg,rank,ind,phase⟩ := success
  let s := S P w.1.val.1 w.1.val.2
  let hs := P.within_support (materialRawDecode w.1.val.1,w.1.val.2) w.1.property
  let t := (w.1.val,w.2)
  let ξ := P.cotangentReindex s hs (prog.u j t)
  let y := P.movingStressMarkMap b q a ha imm w
  obtain ⟨_,physical,_⟩ := prog.physical t member
  have hj := physical.2.2 j
  refine ⟨ξ,prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j,hj.2.2.1,?_,rank,ind,
    phase (gaussianCovectorCoordinates b y.val.2.1.proj ξ)⟩
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,⟨1,one_pos,(scaleMarkedStress_one y).symm⟩,
    HEq.rfl,rfl,hj.2.2.2.1,schur,reg⟩

theorem SignedGaussianDirection.of_positive_scale (y : Moving radius B) {c : ℝ} (hc : 0<c)
    (scaled : Signed (scaleMarkedStress c y)) : Signed y := by
  obtain ⟨ξ,pair,positive,chart,rank,ind,phase⟩ := scaled
  change 0<sign*originalSquare (I := IM) y.val.2.1.proj ξ (c • y.val.2.1.snd) at positive
  rw [map_smul,smul_eq_mul] at positive
  have original : 0<sign*originalSquare (I := IM) y.val.2.1.proj ξ y.val.2.1.snd := by
    by_contra hn
    have nz := mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hn)
    linarith only [show sign*(c*originalSquare (I := IM) y.val.2.1.proj ξ y.val.2.1.snd)=
      c*(sign*originalSquare (I := IM) y.val.2.1.proj ξ y.val.2.1.snd) by ring,nz,positive]
  refine ⟨ξ,pair,original,?_,rank,ind,phase⟩
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,⟨c',hc',hit⟩,rest⟩ := chart
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,j,member,
    ⟨c'*c,mul_pos hc' hc,hit.trans (scaleMarkedStress_mul c' c y)⟩,rest⟩

/-- Positive rescaling allows one common rotation to handle all nonzero tensors. -/
theorem gaussian_directions_of_unit_election (p : Parameter)
    (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ s : ℝ,s=1 ∨ s= -1 →
      OriginalGaussianUnitAt b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q s y)
    (y : Moving radius B) (hp : y.val.1=p) (nz : y.val.2.1.snd≠0) :
    ∀ s : ℝ,s=1 ∨ s= -1 → SignedGaussianDirection (b := b) (q := q) (imm := imm) (sign := s) (ord := ord) y := by
  obtain ⟨c,hc,unit⟩ := exists_unit_on_marked_ray g y nz
  intro s hs
  exact SignedGaussianDirection.of_positive_scale b y hc
    (OriginalGaussianUnitAt.physical_direction b (success _ unit hp s hs))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
