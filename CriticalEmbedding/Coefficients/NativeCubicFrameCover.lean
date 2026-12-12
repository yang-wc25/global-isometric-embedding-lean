import CriticalEmbedding.Coefficients.NativeCubicProjectedCharts
import CriticalEmbedding.SignedPencils.P03.GlobalCubicFrameCover

/-! # Simultaneous original cubic fibers over variable right planes

The 384 ordered right-frame vectors live in a fixed finite-dimensional
ambient space. Passing to countably many neighborhoods of these vectors
allows the original kernel, its four right planes, and the material mark
to vary after a single choice of the rotation. -/

noncomputable section
set_option quotPrecheck false
open Set Function Filter MeasureTheory Module GlobalEmbedding.Paper
open scoped Classical ContDiff Topology MeasureTheory
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Equatorial CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open Bundle Manifold Matrix CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped BigOperators InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basis:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basis) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ


local notation "Axes" P:arg p:arg U:arg => MarkedMaterialCubicAxes p U ChartSpace (Velocities P)
local notation "CubicFiberDim" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "RawDim" => Module.finrank ℝ Raw
local notation "Fee" k:arg => (k<RawDim+4*CubicFiberDim)

local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))
local notation "RightAxes" piv:arg => AmbientRightFrameAxes piv 96

/-- An ordered basis of the actual right intersection for each nominated
direction, along with the other genuine geometric tests on the same
operator. The source operator is always the original raw compression. -/
def MaterialKernelPatch.ambientFourFailure (piv : Fin 4 → CubicWitnessPivot Cov ℝ)
    (q : Parameter) (x : Point P) (hq : (q,x.1)∈P.rawSource) (a : RightAxes piv)
    (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) : Prop :=
  let W := Forms b P x
  let C₀ := P.cubicCompression b q x (P.within_support (materialRawDecode (n := n) q,x.1) hq) imm
  let u := originalRightFrameDirections piv a
  (∃ R : (i : Fin 4) → Basis (Fin 96) ℝ (rightAt W C₀ (u i)),
    ∀ i j, a.2 i j=(R i j : Cov)) ∧
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W.subtype.flip (u j.1)).flip (a.2 j.1 j.2)) ∧
    (∃ L : (i : Fin 4) → Basis (Fin 96) ℝ (leftAt W C₀ (u i)),
      LinearIndependent ℝ (fun j : FourCubicIndex 96 => (L j.1 j.2 : C₀.ker))) ∧
    (∀ i,Surjective (intrinsicTerminalSchur W (RegSpace P x) C₀ (u i))) ∧
    ∀ i,allPairsCubicFailure W C₀ (u i) (P.cubicBeta x) (P.cubicMask x)

/-- The output no longer keeps a choice of plane coordinates or of
basis. It consists solely of the rotations and four directions. -/
def MaterialKernelPatch.ambientFailures (piv : Fin 4 → CubicWitnessPivot Cov ℝ)
    (S : Set (RightAxes piv)) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) :
    Set (Parameter×Directions) :=
  {r | ∃ a∈S,∃ x : Point P,∃ hq : (r.1,x.1)∈P.rawSource,(P.rawRead (r.1,x.1)).2=x.2 ∧
    P.ambientFourFailure b piv r.1 x hq a imm ∧
    (fun i => realRowCoordinates Cov (originalRightFrameDirections piv a i))=r.2}

private theorem basis_span_in_ambient {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} («D» : Submodule ℝ V) (R : Basis (Fin k) ℝ «D») :
    Submodule.span ℝ (range (fun i => (R i : V)))=«D» := by
  change Submodule.span ℝ (range («D».subtype ∘ R))=«D»
  rw [Set.range_comp,← Submodule.map_span,R.span_eq,Submodule.map_top,Submodule.range_subtype]

/-- A moving ambient frame represented in a Grassmann chart has exactly
the same right space and induces independent readings. Changing the
basis has no effect on the actual left spaces, Schur maps or cubic tests. -/
theorem MaterialKernelPatch.failure_in_right_chart (piv : Fin 4 → CubicWitnessPivot Cov ℝ)
    (planes : Fin 4 → Submodule ℝ Cov) (R : (i : Fin 4) → Basis (Fin 96) ℝ (planes i))
    (q : Parameter) (x : Point P) (hq : (q,x.1)∈P.rawSource) (a : RightAxes piv)
    (s : FourCubicAxes piv planes) (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z))
    (hu : ∀ i,movingCubicDirection piv planes s i=originalRightFrameDirections piv a i)
    (hsp : ∀ i,Submodule.span ℝ (range (movingCubicRight piv planes R s i))=
      Submodule.span ℝ (range (a.2 i)))
    (bad : P.ambientFourFailure b piv q x hq a imm) :
    P.geometricFourFailure b piv planes R q (x,s) hq imm := by
  let W := Forms b P x
  let C₀ := P.cubicCompression b q x (P.within_support (materialRawDecode (n := n) q,x.1) hq) imm
  let u := originalRightFrameDirections piv a
  obtain ⟨⟨B,hB⟩,mixed,left,schur,fail⟩ := bad
  have right (i) : Submodule.span ℝ (range (a.2 i))=rightAt W C₀ (u i) := by
    rw [funext (hB i)]
    exact basis_span_in_ambient _ _
  have mixed' := independent_readings_of_equal_spans (fun i => (W.subtype.flip (u i)).flip)
    a.2 (movingCubicRight piv planes R s) (fun i => (hsp i).symm) mixed
  change (∀ i,Submodule.span ℝ (range (movingCubicRight piv planes R s i))=
    rightAt W C₀ (movingCubicDirection piv planes s i)) ∧ _
  refine ⟨fun i => ?_,?_,?_,?_,?_⟩
  · rw [hu i]
    exact (hsp i).trans (right i)
  · simpa only [hu] using mixed'
  · simpa only [hu] using left
  · simpa only [hu] using schur
  · simpa only [hu] using fail

/-- Use the frame vectors as fixed ambient coordinates before taking
a raw fiber. The four intersections can therefore differ at every
raw rotation and every material mark. -/
theorem MaterialKernelPatch.variable_right_frame_charts
    (imm : ∀ z,Injective (mfderiv IM 𝓘(ℝ,Amb) f z)) (piv : Fin 4 → CubicWitnessPivot Cov ℝ)
    (coordinateCharts : ∀ (planes : Fin 4 → Submodule ℝ Cov)
      (R : (i : Fin 4) → Basis (Fin 96) ℝ (planes i)),
      smoothImagesIn (P.projectedFailures b piv planes R univ imm) univ (fun k => Fee k)) :
    smoothImagesIn (P.ambientFailures b piv univ imm) univ (fun k => Fee k) := by
  let S : Set (RightAxes piv) := {a | ∃ (q : Parameter) (x : Point P),
    ∃ hq : (q,x.1)∈P.rawSource,P.ambientFourFailure b piv q x hq a imm}
  have localCharts (i : S) : ∃ N : Set (RightAxes piv),IsOpen N ∧ i.val∈N ∧
      smoothImagesIn (P.ambientFailures b piv N imm) univ (fun k => Fee k) := by
    obtain ⟨q,x,hq,hfail⟩ := i.property
    let W := Forms b P x
    let C₀ := P.cubicCompression b q x (P.within_support (materialRawDecode (n := n) q,x.1) hq) imm
    let planes j := rightAt W C₀ (originalRightFrameDirections piv i.val j)
    obtain ⟨⟨R,hR⟩,_,_,_,_⟩ := hfail
    obtain ⟨N,openN,base,lift⟩ := lift_four_right_frame_neighborhood piv planes R i.val.1
      univ isOpen_univ (mem_univ _)
    have hvec : (fun j l => (R j l : Cov))=i.val.2 := funext fun j => funext fun l => (hR j l).symm
    have here : i.val∈N := by
      rw [hvec] at base
      exact base
    refine ⟨N,openN,here,(coordinateCharts planes R).mono ?_ (Subset.rfl) (fun _ paid => paid)⟩
    rintro ⟨u,y⟩ ⟨v,hv,z,hu,second,bad,dirs⟩
    obtain ⟨s,_,dir,spans⟩ := lift v hv
    have same := P.failure_in_right_chart b piv planes R u z hu v s imm dir spans bad
    refine ⟨(z,s),mem_univ _,hu,second,same,?_⟩
    exact (funext fun j => congrArg (realRowCoordinates Cov) (dir j)).trans dirs
  choose N openN here charts using localCharts
  have covers : S⊆⋃ i : S,N i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,here ⟨x,hx⟩⟩
  obtain ⟨A,count,sub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover N openN covers
  letI : Countable A := count.to_subtype
  apply (smoothImagesIn.iUnion (fun i : A => charts i.val)).mono _ (Subset.rfl) (fun _ h => h)
  rintro ⟨q,y⟩ ⟨a,_,x,hq,second,bad,dir⟩
  obtain ⟨i,hi,inside⟩ := mem_iUnion₂.mp (sub (show a∈S from ⟨q,x,hq,bad⟩))
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,a,inside,x,hq,second,bad,dir⟩

/-- Original rotating-field charts for arbitrary moving right bases,
with the register, erasure and same-mark submersion supplied by the
actual paid material geometry. -/
theorem MaterialKernelPatch.all_original_frame_charts
    (tail : 6400*(2048+1)≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (pick : Fin 2 ↪ Fin 96) :
    smoothImagesIn (P.ambientFailures b piv univ imm) univ (fun k => Fee k) :=
  P.variable_right_frame_charts b imm piv (fun planes R => P.all_four_projection b g tail imm hf hflag hsite
    hκ geom floor numeric sw K O η installed piv planes R pick)

end MaterialPatchProofs

section Elected

local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "CubicFiberDim" => (n-1-96*96)
local notation "RawDim" => Module.finrank ℝ Raw
local notation "Ωold" => materialSpray (f := f)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

/-- Use the finite material atlas already elected for this slow field.
An arbitrary additional conull predicate and any neighborhood of zero
are allowed before choosing the common rotation. For a given test the
same direction parameter works on every chart and for every represented
original mark, for the entire countable menu of affine direction charts. -/
theorem elect_material_four_frame_fiber {F : Type*} [Countable F]
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (atlas : NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (tail : 6400*(2048+1)≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (piv : F → Fin 4 → CubicWitnessPivot Cov ℝ) (pick : Fin 2 ↪ Fin 96)
    (extra : Parameter → Prop) (regular : ∀ᵐ q : Parameter,extra q)
    (V : Set Parameter) (openV : IsOpen V) (origin : 0∈V) :
    ∃ (q : Parameter) (a : ℝ),0<a ∧ q∈V ∧ extra q ∧ materialRawDecode (n := n) q∈Metric.ball (0:Raw) a ∧
      (∀ k : Marks,(∀ i,3≤finrank ℝ (Ωold radius B (materialRawDecode (n := n) q) (k.1,k.2.2) i).toLinearMap.range) ∧
        Surjective (MC radius B (materialRawDecode (n := n) q) k)) ∧
      ∃ centers : Finset ((M×Angles)×M),∃ (U : (↥centers) → Set ChartSpace)
        (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type)
        (charts : ∀ j : ↥centers,L j → Patch ord radius B (μ j)),
        (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
        (∀ k : Marks,∃ j : ↥centers,∃ x∈U j,∃ l : L j,sprayMark ord (μ j x)=k ∧
          (q,x)∈(charts j l).rawSource) ∧
        ∀ (T : Set (Fin 4 → RealChartSpace CubicFiberDim)) (φ : (Fin 4 → RealChartSpace CubicFiberDim) → Directions)
          (x : Fin 4 → RealChartSpace CubicFiberDim),IsOpen T → x∈T → ContDiffAt ℝ ∞ φ x →
          Injective (fderiv ℝ φ x) → ∃ w∈T,∀ j l e,(q,φ w)∉(charts j l).ambientFailures b (piv e) univ imm := by
  obtain ⟨a,ha,physical,centers,U,μ,chartSmooth,_,represented,patches⟩ := atlas
  choose L count charts source using patches
  letI : ∀ j,Countable (L j) := count
  let Index := (j : ↥centers) × (L j × F)
  let S := fun i : Index => (charts i.1 i.2.1).ambientFailures b (piv i.2.2) univ imm
  have covers (i : Index) : smoothImagesIn (S i) univ (fun k => k<RawDim+4*CubicFiberDim) :=
    (charts i.1 i.2.1).all_original_frame_charts b g tail imm hf hflag hsite hκ geom floor
      numeric sw K O η installed (piv i.2.2) pick
  have fibers := ae_direction_outside_union (p := RawDim) (d := n-1-96*96) S covers
  let e := materialRawDecode (n := n)
  let near : Set Parameter := V ∩ e ⁻¹' Metric.ball (0:Raw) a
  have hnear : IsOpen near := openV.inter (Metric.isOpen_ball.preimage e.continuous)
  have h₀ : (0:Parameter)∈near := ⟨origin,by simpa only [mem_preimage,map_zero,Metric.mem_ball,dist_self] using ha⟩
  obtain ⟨q,hq,hext,hfiber⟩ := ((frequently_ae_mem_iff.mpr ((hnear.measure_pos volume ⟨0,h₀⟩).ne')).and_eventually
    (regular.and fibers)).exists
  refine ⟨q,a,ha,hq.1,hext,hq.2,physical _ hq.2,centers,U,μ,L,charts,chartSmooth,?_,?_⟩
  · intro k
    obtain ⟨j,x,hx,orig⟩ := represented k
    have mem : (e q,x)∈⋃ i,(charts j i).source := by
      rw [(source j).1]
      exact ⟨hq.2,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact ⟨j,x,hx,i,orig,hi⟩
  · intro T φ x ho hx hφ hi
    obtain ⟨w,hw,avoid⟩ := hfiber T φ x ho hx hφ hi
    exact ⟨w,hw,fun j l i => avoid ⟨j,l,i⟩⟩

end Elected

#print axioms MaterialKernelPatch.failure_in_right_chart
#print axioms MaterialKernelPatch.all_original_frame_charts
#print axioms elect_material_four_frame_fiber

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
