import CriticalEmbedding.Coefficients.NativeMarkedStressSections

/-! Physical signed data on true open subsets of the marked kernel
space. All subsequent shrinkings of the common numerical chart
retain the original marked stress in the interior of their image. -/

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

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P => (Label → Nrm (μ P.center.2).1.1)
local notation "Point" P => (ChartSpace×Velocities P)
local notation "BaseOp" P => (P.compression P.center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (P.cubicOperator b s)

private local instance fullMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Admitted" q:arg => {x : ChartSpace // (q,x)∈P.rawSource}
local notation "Physical" q:arg => OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q
local notation "MarkOf" y:arg => (y.val.1.proj,y.val.2)
local notation "NativeAt" x:arg => sprayMark ord (μ x)
local notation "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

/-- One set of smooth arrays serves every physical marked stress in
the recovered open neighborhood. Smaller open chart neighborhoods
are allowed after choosing quantitative compact cores. -/
def MaterialKernelPatch.openPhysicalGroupData (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (y : Physical q) (sign : ℝ) : Prop :=
  let C₀ := AtCompression q a ha imm
  let W₀ := Forms b P (MarkAt q a)
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let Z := ChartSpace × CubicKernelCoordinates C₀.ker
  let π := P.originalStressMarkMap b q a ha imm
  ∃ (onto : Surjective C₀) (τ : C₀.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
    let c : Z := (a,enc τ)
    ∃ F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) (originalMaterialPivot pivot)
      (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n,
      finrank ℝ plane=n/9 ∧ π (⟨a,ha⟩,enc τ)=y ∧
      ∃ (U : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
        (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker) (col : Z → G → Label → Table),
        IsOpen U ∧ c∈U ∧
          (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j c i=enc ((F.mark j).leftVector i)) ∧
          (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
            (∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) ∧
            (∀ i,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q w.1 (u j w) (r j w i)) U) ∧
            ∀ h,ContDiffOn ℝ ∞ (fun w => col w j h) U) ∧
          (∀ w∈U,∃ hx : (q,w.1)∈P.rawSource,
            P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane (originalMaterialPivot pivot)
              (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w)) ∧
          ∀ V : Set Z,IsOpen V → c∈V → V⊆U →
            ∃ O : Set (Physical q),IsOpen O ∧ y∈O ∧
              ∀ y'∈O,∃ w : Admitted q × CubicKernelCoordinates C₀.ker,
                (w.1.val,w.2)∈V ∧ π w=y'

theorem MaterialKernelPatch.physical_group_open_sets (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (elected : P.physicalGroupNeighborhoodAt b q a ha imm)
    (y : Physical q) (at_y : NativeAt a=MarkOf y) (nonzero : y.val.1.snd≠0) (sign : ℝ) (hs : sign=1 ∨ sign= -1) :
    P.openPhysicalGroupData b q a ha imm y sign := by
  intro C₀ W₀ enc Z π
  let source : Admitted q := ⟨a,ha⟩
  let v := P.originalStressRecovery b q a ha imm a (P.originalStressAnchor y.val.1)
  let native := P.nativeStressAtMark b q a ha imm
  let σ := native (enc.symm v)
  have center : π (source,v)=y := P.originalStressMarkMap_decode b q a ha imm source y at_y
  have nz : (π (source,v)).val.1.snd≠0 := center.symm ▸ nonzero
  have hσ : σ≠0 := by
    intro zero
    apply nz
    change (native (P.stress_between_marks b q a ha a ha imm (enc.symm v))).val=0
    rw [P.stress_between_marks_refl]
    exact congrArg Subtype.val zero
  obtain ⟨onto,plane,j,dim,F,data⟩ := elected σ hσ sign hs
  let τ := native.symm σ
  have he : enc τ=v := by
    dsimp only [τ,σ]
    rw [native.symm_apply_apply,enc.apply_symm_apply]
  let c : Z := (a,enc τ)
  have base : π (source,enc τ)=y := he.symm ▸ center
  obtain ⟨U,u,r,l,col,op,hU,init,smooth,good⟩ := data
  refine ⟨onto,τ,plane,j,F,dim,base,U,u,r,l,col,op,hU,init,smooth,good,?_⟩
  intro V oV hV sub
  have near := P.original_stress_open_image b q a ha imm (source,enc τ) V oV hV
  rw [base] at near
  obtain ⟨O,inO,oO,point⟩ := mem_nhds_iff.mp near
  exact ⟨O,oO,point,fun y' present => inO present⟩

end Patch

/-- Uniformity over the original marked stresses is now a genuine
open-cover question on the physical total space. The elected
parameter and the chart used for the two signs stay fixed. -/
theorem OriginalRegularSignedGroupRotation.original_open_groups
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (y : OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q)
    (nonzero : y.val.1.snd≠0) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=(y.val.1.proj,y.val.2) ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → P.openPhysicalGroupData b q a ha imm y sign := by
  obtain ⟨μ,P,a,ha,hit,atAll⟩ := OriginalRegularSignedGroupRotation.full_physical_groups_at b D raw z m ρ sf θ d ds ε δ C code
    ord radius B imm q room hf hflag hsite elected (y.val.1.proj,y.val.2)
  exact ⟨μ,P,a,ha,hit,fun sign hs => P.physical_group_open_sets b q a ha imm atAll y hit nonzero sign hs⟩

#print axioms MaterialKernelPatch.physical_group_open_sets
#print axioms OriginalRegularSignedGroupRotation.original_open_groups

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
