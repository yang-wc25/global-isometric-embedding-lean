import CriticalEmbedding.Coefficients.NativeGaussianUnitElection

/-! The winning physical Gaussian directions for every original nonzero stress. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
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
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f


open CategoryTheory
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
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)




open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

local notation "SF" => SymmetricSquare Model
local notation "Cot" x:arg => (TangentSpace IM x →L[ℝ] ℝ)
local notation "Pairs" => (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ)
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q : Parameter} {sign : ℝ}

def scaleMarkedStress (c : ℝ) (y : Moving radius B) : Moving radius B :=
  ⟨(y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x) y.val.2.1.proj (c • y.val.2.1.snd),y.val.2.2)),
    (chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode (n := n) y.val.1)
      (y.val.2.1.proj,y.val.2.2)).smul_mem c y.property⟩

private theorem scaleMarkedStress_one (y : Moving radius B) : scaleMarkedStress 1 y=y := by
  apply Subtype.ext
  exact congrArg (fun T : Old y.val.2.1.proj =>
    (y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x)
      y.val.2.1.proj T,y.val.2.2))) (one_smul ℝ y.val.2.1.snd)

private theorem scaleMarkedStress_mul (c t : ℝ) (y : Moving radius B) :
    scaleMarkedStress c (scaleMarkedStress t y)=scaleMarkedStress (c*t) y := by
  apply Subtype.ext
  exact congrArg (fun T : Old y.val.2.1.proj =>
    (y.val.1,(TotalSpace.mk' SF (E := fun x : M => Old x)
      y.val.2.1.proj T,y.val.2.2))) (smul_smul c t y.val.2.1.snd)

private theorem unitBilinearRay {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : LinearMap.BilinForm ℝ V) (T : V) (pos : 0 < F T T) :
    ∃ c : ℝ,0<c ∧ F (c • T) (c • T)=1 := by
  let r := Real.sqrt (F T T)
  have hr : 0<r := Real.sqrt_pos.mpr pos
  have power : r^2=F T T := Real.sq_sqrt pos.le
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←pow_two,inv_pow,power,inv_mul_cancel₀ pos.ne']

theorem exists_unit_on_marked_ray (y : Moving radius B) (nz : y.val.2.1.snd≠0) :
    ∃ c>0,scaleMarkedStress c y∈UnitAt radius B := by
  obtain ⟨c,hc,unit⟩ := unitBilinearRay (stressMetricForm g y.val.2.1.proj) y.val.2.1.snd
    (by apply stressMetricForm_pos; exact nz)
  refine ⟨c,hc,?_⟩
  exact unit

private theorem unscaleLinearSign {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (T : V) {a c : ℝ} (hc : 0<c)
    (h : 0<a*L (c • T)) : 0<a*L T := by
  rw [map_smul,smul_eq_mul,mul_left_comm a c] at h
  by_contra hn
  exact (not_le_of_gt h) (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hn))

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
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X := Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F)
        (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
        let t := (w.1.val,w.2)
        let s' := S P w.1.val.1 w.1.val.2
        let hs := P.within_support (materialRawDecode (n := n) w.1.val.1,w.1.val.2) w.1.property
        let W' := Forms P s'
        let C' := Cmp P w.1.val.1 w.1.val.2 w.1.property imm
        t∈prog.region ∧ (∃ c>0,P.movingStressMarkMap b q a ha imm w=scaleMarkedStress c y) ∧
          HEq ξ (P.cotangentReindex s' hs (prog.u j t)) ∧
          pair=prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j ∧
          finrank ℝ (rightAt W' C' (prog.u j t))=96 ∧
          Surjective (intrinsicTerminalSchur W' (plane⊓(originalMaterialPivot (X := Cov) pivot).read.ker) C' (prog.u j t)) ∧
          Surjective (intrinsicTerminalSchur W' (Register P s') C' (prog.u j t))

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
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,member,hit,j,schur,reg,rank,ind,phase⟩ := success
  subst y
  let s := S P w.1.val.1 w.1.val.2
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
  let L := NativeStress.originalSquare (I := IM) y.val.2.1.proj ξ
  have original : 0<sign*L y.val.2.1.snd :=
    unscaleLinearSign L.toLinearMap y.val.2.1.snd hc positive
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
  obtain ⟨c,hc,unit⟩ := exists_unit_on_marked_ray g y nz
  intro s hs
  exact SignedGaussianDirection.of_positive_scale b y hc
    (OriginalGaussianUnitAt.physical_direction b (success _ unit hp s hs))

#print axioms scaleMarkedStress
#print axioms exists_unit_on_marked_ray
#print axioms gaussianCovectorCoordinates
#print axioms GaussianDirectionChart
#print axioms SignedGaussianDirection
#print axioms OriginalGaussianUnitAt.physical_direction
#print axioms SignedGaussianDirection.of_positive_scale
#print axioms gaussian_directions_of_unit_election

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
