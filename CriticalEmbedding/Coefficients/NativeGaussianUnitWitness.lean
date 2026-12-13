import CriticalEmbedding.Coefficients.NativeGaussianChartElection
import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket

/-! A stable Gaussian neighborhood supplies the pointwise physical witness. -/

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
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds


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

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "GaussianPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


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

-- Keep the moving chart maps opaque to unification of the window fields.
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead MaterialKernelPatch.RawSignedProgram.gaussianMatrices
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

def originalGaussianBasis (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : M) :
    CriticalEmbedding.E (n-1) ≃ₗᵢ[ℝ] Nrm x :=
  ((stdOrthonormalBasis ℝ (Nrm x)).reindex (finCongr
    (referenceHorizontalNormal_finrank (I := IM) (n := n) f (by simp [CriticalEmbedding.E]) x (imm x)))).repr.symm

def originalGaussianTangent (x : M) : Module.Basis (Fin n) ℝ (TangentSpace IM x) :=
  b.map (chart_tangent_equiv (mem_extChartAt_source (I := IM) x)).choose.symm.toLinearEquiv

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

/-- A full signed program, one of its original stress coordinates, and
one successful group at the stated physical parameter and mark. -/
def OriginalGaussianUnitAt (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (base : Parameter) (sign : ℝ) (y : Moving radius B) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : GaussianPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
    let s := S P base a
    let cmp := Cmp P base a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X := Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b base a ha imm F)
        (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        let t := (w.1.val,w.2)
        t∈prog.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧ ∃ j : Fin (n/(17*96)),
          let pair := prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j
          let X := columnsOfRealImag (pair.1 0) (pair.1 1)
          let A := columnsOfRealImag (pair.2 0) (pair.2 1)
          let s' := S P w.1.val.1 w.1.val.2
          let W' := Forms P s'
          let C' := Cmp P w.1.val.1 w.1.val.2 w.1.property imm
          Surjective (intrinsicTerminalSchur W' (plane ⊓ (originalMaterialPivot (X := Cov) pivot).read.ker) C' (prog.u j t)) ∧
            Surjective (intrinsicTerminalSchur W' (Register P s') C' (prog.u j t)) ∧
            9≤((phaseRowGram X A).map Complex.re).rank ∧
            (∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun k => physicalReadingForms X A k v)) ∧
            ∀ ξ : (Fin n → ℝ) →L[ℝ] ℝ,HasMarkedPhysicalPhase (physicalPairMap pair.1) (physicalPairMap pair.2)
              (Pi.single 0 1) (Pi.single 1 1) ξ

def OriginalGaussianNeighborhoodAt (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (base : Parameter) (sign : ℝ) (y : Moving radius B) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : GaussianPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
    let s := S P base a
    let cmp := Cmp P base a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X := Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b base a ha imm F)
        (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        let t := (w.1.val,w.2)
        t∈prog.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧ ∃ j : Fin (n/(17*96)),
          let pair := prog.gaussianMatrices b P Names (NB imm μ) (TC μ) t j
          let X := columnsOfRealImag (pair.1 0) (pair.1 1)
          let A := columnsOfRealImag (pair.2 0) (pair.2 1)
          let s' := S P w.1.val.1 w.1.val.2
          let W' := Forms P s'
          let C' := Cmp P w.1.val.1 w.1.val.2 w.1.property imm
          Surjective (intrinsicTerminalSchur W' (plane ⊓ (originalMaterialPivot (X := Cov) pivot).read.ker) C' (prog.u j t)) ∧
            Surjective (intrinsicTerminalSchur W' (Register P s') C' (prog.u j t)) ∧
            9≤((phaseRowGram X A).map Complex.re).rank ∧
            (∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun k => physicalReadingForms X A k v)) ∧
            (∃ V : Set ((Parameter × ChartSpace) × CubicKernelCoordinates cmp.ker),IsOpen V ∧ t∈V ∧
              V⊆prog.region ∧ ∀ t'∈V,∃ hx : t'.1∈P.rawSource,
                let s'' := S P t'.1.1 t'.1.2
                let W'' := Forms P s''
                let C'' := Cmp P t'.1.1 t'.1.2 hx imm
                Surjective (intrinsicTerminalSchur W'' (plane⊓(originalMaterialPivot (X := Cov) pivot).read.ker) C'' (prog.u j t')) ∧
                  Surjective (intrinsicTerminalSchur W'' (Register P s'') C'' (prog.u j t'))) ∧
            ∀ ξ : (Fin n → ℝ) →L[ℝ] ℝ,HasMarkedPhysicalPhase (physicalPairMap pair.1) (physicalPairMap pair.2)
              (Pi.single 0 1) (Pi.single 1 1) ξ

local notation "Success" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

local notation "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

set_option maxHeartbeats 3000000 in
variable {«D» raw z m ρ sf θ d ds ε δ C code} in
theorem OriginalGaussianNeighborhoodAt.to_point {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)} {q : Parameter} {sign : ℝ} {y : Moving radius B}
    (stable : Stable ord radius B imm q sign y) : Success ord radius B imm q sign y := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,j,schur,reg,rank,ind,_,phase⟩ := stable
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,j,schur,reg,rank,ind,phase⟩

#print axioms OriginalGaussianNeighborhoodAt.to_point

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
