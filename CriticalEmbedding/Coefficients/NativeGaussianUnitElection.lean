import CriticalEmbedding.Coefficients.NativeGaussianChartElection
import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.Coefficients.OriginalCompleteNormalPacket

/-! A common raw parameter for all original unit stresses, both signs, and the whole closed marked slab. -/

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

private theorem simultaneousSignWindow {P Y : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] (ν : Measure P) (q : P) (K : Set Y) (atP : Y → P)
    (valid : ℝ → Y → Prop)
    (one : ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ∃ r : ℝ, 0 < r ∧ ∀ᵐ p ∂ν, p ∈ Metric.closedBall q r →
        ∀ y ∈ K, atP y = p → valid sign y) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ p ∂ν, p ∈ Metric.closedBall q r →
      ∀ y ∈ K, atP y = p → ∀ sign : ℝ, sign = 1 ∨ sign = -1 → valid sign y := by
  obtain ⟨rp,hp,pos⟩ := one 1 (Or.inl rfl)
  obtain ⟨rm,hm,neg⟩ := one (-1) (Or.inr rfl)
  refine ⟨min rp rm,lt_min hp hm,?_⟩
  filter_upwards [pos,neg] with p yes no
  intro inside y hy eq sign hs
  rcases hs with rfl | rfl
  · exact yes (Metric.closedBall_subset_closedBall (min_le_left _ _) inside) y hy eq
  · exact no (Metric.closedBall_subset_closedBall (min_le_right _ _) inside) y hy eq

private theorem finiteUnitWindow {P Y J : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] (ν : Measure P) (q : P) (K : Set Y) (atP : Y → P)
    (valid : Y → Prop) (O : J → Set Y)
    (rules : ∀ j, ∀ᵐ p ∂ν, ∀ y ∈ O j, atP y = p → valid y)
    (covering : ∃ (s : Finset J) (r : ℝ), 0 < r ∧
      ∀ y ∈ K, atP y ∈ Metric.closedBall q r → ∃ j ∈ s, y ∈ O j) :
    ∃ r : ℝ, 0 < r ∧ ∀ᵐ p ∂ν, p ∈ Metric.closedBall q r →
      ∀ y ∈ K, atP y = p → valid y := by
  classical
  obtain ⟨s,r,hr,coverAt⟩ := covering
  refine ⟨r,hr,?_⟩
  have all : ∀ᵐ p ∂ν, ∀ j : ↥s, ∀ y ∈ O j.val, atP y = p → valid y :=
    ae_all_iff.mpr fun j => rules j.val
  filter_upwards [all] with p ok
  intro small y hy key
  obtain ⟨j,mem,hj⟩ := coverAt y hy (by simpa only [key] using small)
  exact ok ⟨j,mem⟩ y hj key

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
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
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
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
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

variable {«D» raw z m ρ sf θ d ds ε δ C code} in
theorem OriginalGaussianNeighborhoodAt.to_point {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)} {q : Parameter} {sign : ℝ} {y : Moving radius B}
    (stable : Stable ord radius B imm q sign y) : Success ord radius B imm q sign y := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,j,schur,reg,rank,ind,_,phase⟩ := stable
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,j,schur,reg,rank,ind,phase⟩

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
theorem OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_sign
    (hn : 16320≤n) (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter)
    (regular : MaterialPairRegular z (f := f) width.le radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q)
    (sign : ℝ) (hsign : sign=1 ∨ sign= -1) :
    ∃ r : ℝ,0<r ∧ ∀ᵐ p : Parameter,p∈Metric.closedBall q r →
      ∀ y∈UnitAt radius B,y.val.1=p → Stable width.le radius B imm q sign y := by
  classical
  let Y := Moving radius B
  let K := UnitAt radius B
  let J := {y : Y // y∈K ∧ y.val.1=q}
  have localChart (j₀ : J) : ∃ O : Set Y,IsOpen O ∧ j₀.val∈O ∧
      ∀ᵐ p : Parameter,∀ y∈O,y.val.1=p → Stable width.le radius B imm q sign y := by
    let y := j₀.val
    let k : Marks := (y.val.2.1.proj,y.val.2.2)
    obtain ⟨_,_,μ,_,_,P,_,covers,good⟩ := elected
    obtain ⟨h,a,_,l,hit,ha⟩ := covers k
    let T := P h l
    have nz : y.val.2.1.snd≠0 := by
      intro zero
      have unit := j₀.property.1
      change stressMetricCLM g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd=1 at unit
      simpa only [zero,map_zero,ContinuousLinearMap.zero_apply,zero_ne_one] using unit
    obtain ⟨_,_,_,onto,τ,plane,piv,dim,F,prog,_,_,_,_,atCenter,_⟩ :=
      T.moving_signed_patch_at b width spray ((show 17 * 96 ≤ 16320 by decide).trans hn) q a ha imm hf hflag hsite
        (good h l a ha) y (Prod.ext j₀.property.2.symm hit) nz sign hsign
    let cmp := Cmp T q a ha imm
    let c : CubicKernelCoordinates cmp.ker := cubicKernelCoordinatesEquiv cmp.ker τ
    obtain ⟨U,opened,center,within,ae⟩ := prog.ae_gaussian_chart b T Names (NB imm (μ h)) (TC (μ h))
      hn width spray regular hf hflag hsite hinner hsol gonto
    obtain ⟨Uₛ,openS,centerS,subS,schur⟩ := prog.regular_schur_window width spray hf hflag hsite
    let strip (w : T.rawSource × CubicKernelCoordinates cmp.ker) := (w.1.val,w.2)
    let «π» := T.movingStressMarkMap b q a ha imm
    let x : T.rawSource := ⟨(q,a),ha⟩
    have cs : Continuous strip := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have covered := (T.moving_stress_mark_section b q a ha imm (x,c)).image_mem_nhds
      (((opened.inter openS).preimage cs).mem_nhds (show strip (x,c)∈U∩Uₛ from ⟨center,centerS⟩))
    change «π» '' (strip ⁻¹' (U∩Uₛ)) ∈𝓝 («π» (x,c)) at covered
    rw [show «π» (x,c)=y from atCenter] at covered
    obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp covered
    refine ⟨O,op,mem,?_⟩
    filter_upwards [ae] with p ok
    intro pt hp eq
    obtain ⟨w,hw,hwpt⟩ := sub hp
    change strip w ∈ U ∩ Uₛ at hw
    have par : w.1.val.1 = p :=
      (congrArg (fun y : Y => y.val.1) hwpt).trans eq
    rw [← par] at ok
    have goodHere : prog.gaussianSuccessAt b T Names (NB imm (μ h)) (TC (μ h)) (strip w) :=
      ok w.1.val.2 w.2 hw.1
    obtain ⟨index,rank,ind⟩ := goodHere
    obtain ⟨_,atRows⟩ := schur (strip w) hw.2
    refine ⟨μ h,T,a,ha,onto,τ,plane,piv,dim,F,prog,w,within hw.1,hwpt,index,
      (atRows index).1,(atRows index).2,rank,ind,⟨Uₛ,openS,hw.2,subS,?_⟩,?_⟩
    · intro t' ht
      obtain ⟨hx,st⟩ := schur t' ht
      exact ⟨hx,st index⟩
    · intro ξ
      let pair := prog.gaussianMatrices b T Names (NB imm (μ h)) (TC (μ h)) (strip w) index
      apply exists_elected_scalar_phase_and_correction (physicalPairMap pair.1) (physicalPairMap pair.2)
        (Pi.single 0 1) (Pi.single 1 1) ξ
      · simpa only [physicalPairMap_single] using rank
      · simpa only [physicalPairMap_single] using ind
  choose O op atCenter rules using localChart
  have cover (y : Y) (hy : y∈K) (hq : y.val.1=q) : ∃ j : J,y∈O j := ⟨⟨y,hy,hq⟩,atCenter _⟩
  exact finiteUnitWindow (volume : Measure Parameter) q K (fun y => y.val.1)
    (fun y => Stable width.le radius B imm q sign y) O rules
    (movingUnitStressMarks_finite_window b «D» raw z m ρ sf θ d ds ε δ C code g
      width.le radius B imm q elected (J := J) O op cover)

theorem OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both
    (hn : 16320≤n) (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter)
    (regular : MaterialPairRegular z (f := f) width.le radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q) :
    ∃ r : ℝ,0<r ∧ ∀ᵐ p : Parameter,p∈Metric.closedBall q r → ∀ y∈UnitAt radius B,
      y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable width.le radius B imm q sign y := by
  exact simultaneousSignWindow (volume : Measure Parameter) q (UnitAt radius B) (fun y => y.val.1)
    (fun sign y => Stable width.le radius B imm q sign y)
    (OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_sign b «D» raw z m ρ sf θ d ds ε δ C code g
      hn width radius B spray imm q regular hf hflag hsite hinner hsol gonto elected)

theorem OriginalRegularSignedGroupRotation.ae_gaussian_unit_sign
    (hn : 16320≤n) (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter)
    (regular : MaterialPairRegular z (f := f) width.le radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q)
    (sign : ℝ) (hsign : sign=1 ∨ sign= -1) :
    ∃ r : ℝ,0<r ∧ ∀ᵐ p : Parameter,p∈Metric.closedBall q r →
      ∀ y∈UnitAt radius B,y.val.1=p → Success width.le radius B imm q sign y := by

  obtain ⟨r,hr,all⟩ := OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_sign b «D» raw z m ρ sf θ d ds
    ε δ C code g hn width radius B spray imm q regular hf hflag hsite hinner hsol gonto elected sign hsign
  refine ⟨r,hr,all.mono ?_⟩
  intro p atP inside y hy hp
  exact OriginalGaussianNeighborhoodAt.to_point b (atP inside y hy hp)

theorem OriginalRegularSignedGroupRotation.ae_gaussian_unit_both
    (hn : 16320≤n) (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (q : Parameter)
    (regular : MaterialPairRegular z (f := f) width.le radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm q) :
    ∃ r : ℝ,0<r ∧ ∀ᵐ p : Parameter,p∈Metric.closedBall q r → ∀ y∈UnitAt radius B,
      y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Success width.le radius B imm q sign y := by
  exact simultaneousSignWindow (volume : Measure Parameter) q (UnitAt radius B) (fun y => y.val.1)
    (fun sign y => Success width.le radius B imm q sign y)
    (OriginalRegularSignedGroupRotation.ae_gaussian_unit_sign b «D» raw z m ρ sf θ d ds ε δ C code g
      hn width radius B spray imm q regular hf hflag hsite hinner hsol gonto elected)

#print axioms OriginalGaussianNeighborhoodAt.to_point
#print axioms OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_sign
#print axioms OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both
#print axioms OriginalRegularSignedGroupRotation.ae_gaussian_unit_sign
#print axioms OriginalRegularSignedGroupRotation.ae_gaussian_unit_both

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
