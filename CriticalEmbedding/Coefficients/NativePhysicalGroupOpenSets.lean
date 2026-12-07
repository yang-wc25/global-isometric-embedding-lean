import CriticalEmbedding.Coefficients.NativeMarkedStressSections
import CriticalEmbedding.Coefficients.NativeSignedGroupFloors
import CriticalEmbedding.Coefficients.NativeCompactStressMarks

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

/-- Lowering the common floor keeps all four original quantitative
tests on precisely the same physical directions and columns. -/
theorem MaterialKernelPatch.groupChartFloor.mono
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (sign κ κ' : ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) (smaller : κ'≤κ)
    (h : P.groupChartFloor b q a ha x hx imm t sign κ u r l col) :
    P.groupChartFloor b q a ha x hx imm t sign κ' u r l col := by
  obtain ⟨signed,left,weak,cubic⟩ := h
  exact ⟨fun j => smaller.trans (signed j),fun v hv => smaller.trans (left v hv),
    fun v hv => smaller.trans (weak v hv),fun j χ hχ => smaller.trans (cubic j χ hχ)⟩

/-- One quantitative physical neighborhood, retaining the actual
smooth chart arrays, their compact core, and the original marked
stress map. Each point of the physical neighborhood has a preimage
in that very core, on which all four common floors hold. -/
def MaterialKernelPatch.compactPhysicalGroupData
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (y : Physical q)
    (sign κ : ℝ) (O : Set (Physical q)) : Prop :=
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
      ∃ (V K : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
        (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker) (col : Z → G → Label → Table),
        IsOpen V ∧ c∈V ∧ IsCompact K ∧ c∈K ∧ K⊆V ∧
          (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j c i=enc ((F.mark j).leftVector i)) ∧
          (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
            (∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
            (∀ i,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q w.1 (u j w) (r j w i)) V) ∧
            ∀ h,ContDiffOn ℝ ∞ (fun w => col w j h) V) ∧
          (∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
            P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane (originalMaterialPivot pivot)
              (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w)) ∧
          (∀ w∈K,∃ hx : (q,w.1)∈P.rawSource,
            P.groupChartFloor b q a ha w.1 hx imm w.2 sign κ
              (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w)) ∧
          IsOpen O ∧ y∈O ∧
          ∀ y'∈O,∃ w : Admitted q × CubicKernelCoordinates C₀.ker,
            (w.1.val,w.2)∈K ∧ π w=y'

/-- The same elected central group produces both the compact price
window and its open physical image. No independently selected family
is substituted when passing from the chart to physical stresses. -/
theorem MaterialKernelPatch.compact_physical_group_data
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (y : Physical q) (sign : ℝ)
    (data : P.openPhysicalGroupData b q a ha imm y sign) :
    ∃ κ : ℝ,0<κ ∧ ∃ O : Set (Physical q),
      P.compactPhysicalGroupData b q a ha imm y sign κ O := by
  obtain ⟨onto,τ,plane,pivot,F,dim,at_y,_⟩ := data
  let C₀ := AtCompression q a ha imm
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let Z := ChartSpace × CubicKernelCoordinates C₀.ker
  let c : Z := (a,enc τ)
  let π := P.originalStressMarkMap b q a ha imm
  obtain ⟨V,u,r,l,col,oV,hV,initial,smooth,full,prices⟩ :=
    P.compact_full_group_floors b room q a ha imm hf hflag hsite
      onto τ sign plane (originalMaterialPivot pivot) F
  obtain ⟨d,hd,inside⟩ := Metric.mem_nhds_iff.mp (oV.mem_nhds hV)
  let K := Metric.closedBall c (d/2)
  have compact : IsCompact K := isCompact_closedBall _ _
  have point : c∈K := Metric.mem_closedBall_self (half_pos hd).le
  have sub : K⊆V := by
    intro w hw
    exact inside (Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hd)))
  obtain ⟨κ,positive,floor⟩ := prices K compact sub
  have image := P.original_stress_open_image b q a ha imm
    (⟨a,ha⟩,enc τ) (Metric.ball c (d/2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hd))
  rw [at_y] at image
  obtain ⟨O,inO,oO,center⟩ := mem_nhds_iff.mp image
  refine ⟨κ,positive,O,onto,τ,plane,pivot,F,dim,at_y,V,K,u,r,l,col,
    oV,hV,compact,point,sub,initial,smooth,full,floor,oO,center,?_⟩
  intro y' hy
  obtain ⟨w,hw,eq⟩ := inO hy
  exact ⟨w,Metric.ball_subset_closedBall hw,eq⟩

/-- A smaller global price changes no geometric witness of the
physical neighborhood or of its compact preimage. -/
theorem MaterialKernelPatch.compactPhysicalGroupData.mono
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (y : Physical q)
    (sign κ κ' : ℝ) (O : Set (Physical q)) (smaller : κ'≤κ)
    (data : P.compactPhysicalGroupData b q a ha imm y sign κ O) :
    P.compactPhysicalGroupData b q a ha imm y sign κ' O := by
  obtain ⟨onto,τ,plane,pivot,F,dim,at_y,V,K,u,r,l,col,
    oV,hV,compact,point,sub,initial,smooth,full,floor,oO,center,cover⟩ := data
  refine ⟨onto,τ,plane,pivot,F,dim,at_y,V,K,u,r,l,col,
    oV,hV,compact,point,sub,initial,smooth,full,?_,oO,center,cover⟩
  intro w hw
  obtain ⟨hx,test⟩ := floor w hw
  exact ⟨hx,MaterialKernelPatch.groupChartFloor.mono (P := P) b q a ha w.1 hx imm w.2 sign κ κ'
    (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w) smaller test⟩

theorem MaterialKernelPatch.compactPhysicalGroupData.open_center
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (y : Physical q)
    (sign κ : ℝ) (O : Set (Physical q))
    (data : P.compactPhysicalGroupData b q a ha imm y sign κ O) : IsOpen O ∧ y∈O := by
  obtain ⟨onto,τ,plane,pivot,F,dim,at_y,V,K,u,r,l,col,
    oV,hV,compact,point,sub,initial,smooth,full,floor,oO,center,cover⟩ := data
  exact ⟨oO,center⟩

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

/-- A finite physical cover of the actual prescribed unit shell.
Each selected center retains its original chart, all continued group
arrays, a compact preimage, and the common quantitative floor. -/
def OriginalPhysicalFloorCover
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign κ : ℝ) : Prop :=
  let Y := OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
    (lo := lo) (hi := hi) radius B q
  let K := materialUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) g
    (lo := lo) (hi := hi) radius B q
  ∃ (t : Finset K) (O : K → Set Y),
    (∀ y∈t,IsOpen (O y) ∧ y.val∈O y ∧
      ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ)
        (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        sprayMark ord (μ a)=(y.val.val.1.proj,y.val.val.2) ∧
        P.compactPhysicalGroupData b q a ha imm y.val sign κ (O y)) ∧
    K⊆⋃ y∈t,O y

theorem OriginalPhysicalFloorCover.mono
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign κ κ' : ℝ)
    (smaller : κ'≤κ)
    (cover : OriginalPhysicalFloorCover b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign κ) :
    OriginalPhysicalFloorCover b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign κ' := by
  obtain ⟨t,O,chosen,covered⟩ := cover
  refine ⟨t,O,?_,covered⟩
  intro y hy
  obtain ⟨op,center,μ,P,a,ha,hit,data⟩ := chosen y hy
  exact ⟨op,center,μ,P,a,ha,hit,
    MaterialKernelPatch.compactPhysicalGroupData.mono (P := P) b q a ha imm y.val sign κ κ' (O y) smaller data⟩

/-- The unit shell is proved compact in the original tensor bundle.
Its finite open subcover is selected only after every source window
has received all four prices from one and the same continued family. -/
theorem OriginalRegularSignedGroupRotation.original_signed_unit_cover
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (sign : ℝ) (hs : sign=1 ∨ sign= -1) :
    ∃ κ : ℝ,0<κ ∧
      OriginalPhysicalFloorCover b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign κ := by
  classical
  let Y := OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
    (lo := lo) (hi := hi) radius B q
  let K := materialUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) g
    (lo := lo) (hi := hi) radius B q
  have compact : IsCompact K := materialUnitStressMarks_isCompact b D raw z m ρ sf θ d ds ε δ C code g
    ord radius B imm q elected
  have atPoint (y : K) : ∃ κ : ℝ,0<κ ∧ ∃ O : Set Y,IsOpen O ∧ y.val∈O ∧
      ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ)
        (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        sprayMark ord (μ a)=(y.val.val.1.proj,y.val.val.2) ∧
        P.compactPhysicalGroupData b q a ha imm y.val sign κ O := by
    have nonzero : y.val.val.1.snd≠0 := by
      intro zero
      have one := y.property
      change stressMetricCLM g y.val.val.1.proj y.val.val.1.snd y.val.val.1.snd=1 at one
      simpa only [zero,map_zero,ContinuousLinearMap.zero_apply,zero_ne_one] using one
    obtain ⟨μ,P,a,ha,hit,forSign⟩ :=
      OriginalRegularSignedGroupRotation.original_open_groups b D raw z m ρ sf θ d ds ε δ C code
        ord radius B imm q room hf hflag hsite elected y.val nonzero
    obtain ⟨κ,positive,O,data⟩ :=
      P.compact_physical_group_data b room q a ha imm hf hflag hsite y.val sign (forSign sign hs)
    have opened := MaterialKernelPatch.compactPhysicalGroupData.open_center (P := P) b q a ha imm y.val sign κ O data
    exact ⟨κ,positive,O,opened.1,opened.2,μ,P,a,ha,hit,data⟩
  choose price positive O opened center data using atPoint
  have cover : K⊆⋃ y : K,O y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,center ⟨y,hy⟩⟩
  obtain ⟨t,finiteCover⟩ := compact.elim_finite_subcover O opened cover
  obtain ⟨κ,positiveκ,lower⟩ := finite_marked_floor t price (fun y _ => positive y)
  refine ⟨κ,positiveκ,t,O,?_,finiteCover⟩
  intro y hy
  obtain ⟨μ,P,a,ha,hit,chosen⟩ := data y
  exact ⟨opened y,center y,μ,P,a,ha,hit,
    MaterialKernelPatch.compactPhysicalGroupData.mono (P := P) b q a ha imm y.val sign (price y) κ (O y) (lower y hy) chosen⟩

/-- Both signs use the same elected parameter and one positive floor.
The empty manifold and empty unit shell are covered by the same finite
selection proof, with no nonemptiness hypothesis. -/
theorem OriginalRegularSignedGroupRotation.original_signed_unit_cover_uniform
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    ∃ κ : ℝ,0<κ ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      OriginalPhysicalFloorCover b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign κ := by
  obtain ⟨κp,posp,positive⟩ :=
    OriginalRegularSignedGroupRotation.original_signed_unit_cover b D raw z m ρ sf θ d ds ε δ C code g
      ord radius B imm q room hf hflag hsite elected 1 (Or.inl rfl)
  obtain ⟨κm,posm,negative⟩ :=
    OriginalRegularSignedGroupRotation.original_signed_unit_cover b D raw z m ρ sf θ d ds ε δ C code g
      ord radius B imm q room hf hflag hsite elected (-1) (Or.inr rfl)
  refine ⟨min κp κm,lt_min posp posm,?_⟩
  intro sign hs
  rcases hs with rfl | rfl
  · exact OriginalPhysicalFloorCover.mono b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q
      1 κp (min κp κm) (min_le_left _ _) positive
  · exact OriginalPhysicalFloorCover.mono b D raw z m ρ sf θ d ds ε δ C code g ord radius B imm q
      (-1) κm (min κp κm) (min_le_right _ _) negative

#print axioms MaterialKernelPatch.physical_group_open_sets
#print axioms OriginalRegularSignedGroupRotation.original_open_groups
#print axioms MaterialKernelPatch.compact_physical_group_data
#print axioms OriginalRegularSignedGroupRotation.original_signed_unit_cover_uniform

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
