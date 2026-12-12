import CriticalEmbedding.Coefficients.NativeOriginalCubicElection
import CriticalEmbedding.Coefficients.ExceptionalMarkCovers

/-! # Joint charts for the original rotation and four cubic directions

The projection remembers the original raw parameter as well as the four
directions. A countable family of such projections has a single exceptional
set in each raw fiber and can be tested by one immersed direction tuple. -/

noncomputable section
set_option quotPrecheck false

open Set Function Filter MeasureTheory Module GlobalEmbedding.Paper
open scoped Classical ContDiff Topology MeasureTheory
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Equatorial CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch

section Projection

variable {p d G : ℕ} {Y Z A : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The projected coordinates are the original raw rotation and the
ordered directions at a single matched mark. -/
def matchingDirections {I : Type*} (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (mark : ∀ i,RealChartSpace (m i) → Z) (γ : ∀ i,RealChartSpace (m i) → A)
    (u : ∀ i,RealChartSpace (m i) → Fin G → Y)
    (Ω : Set (RealChartSpace p × Z)) (F : RealChartSpace p × Z → A) :
    Set (RealChartSpace p × (Fin G → Y)) :=
  {r | ∃ i t,t∈O i ∧ (r.1,mark i t)∈Ω ∧ F (r.1,mark i t)=γ i t ∧ u i t=r.2}

theorem matchingDirections_charts {I : Type*} [Countable I]
    (m : I → ℕ) (O : ∀ i,Set (RealChartSpace (m i)))
    (mark : ∀ i,RealChartSpace (m i) → Z) (γ : ∀ i,RealChartSpace (m i) → A)
    (u : ∀ i,RealChartSpace (m i) → Fin G → Y)
    (Ω : Set (RealChartSpace p × Z)) (openΩ : IsOpen Ω) (F : RealChartSpace p × Z → A)
    (smoothF : ContDiffOn ℝ ∞ F Ω)
    (epi : ∀ z∈Ω,Surjective (fderiv ℝ (fun q => F (q,z.2)) z.1))
    (fee : ∀ i,m i<finrank ℝ A+G*d) (openO : ∀ i,IsOpen (O i))
    (hm : ∀ i,ContDiffOn ℝ ∞ (mark i) (O i)) (hγ : ∀ i,ContDiffOn ℝ ∞ (γ i) (O i))
    (hu : ∀ i,ContDiffOn ℝ ∞ (u i) (O i)) :
    smoothImagesIn (matchingDirections m O mark γ u Ω F) univ (fun k => k<p+G*d) := by
  choose J c dim V g graphs hit using fun i =>
    same_mark_matching_direction_charts Ω openΩ F smoothF epi (O i) (openO i)
      (mark i) (γ i) (u i) (hm i) (hγ i) (hu i)
  letI : ∀ i,Countable (J i) := c
  let entry (a : (i : I) × J i) :
      Σ k : ℕ,Set (RealChartSpace k) × (RealChartSpace k → RealChartSpace p × (Fin G → Y)) :=
    ⟨dim a.1 a.2,V a.1 a.2,g a.1 a.2⟩
  refine ⟨range entry,countable_range _,?_,?_⟩
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    have budget := (graphs i j).2.2
    have strict := fee i
    refine ⟨?_,(graphs i j).1,(graphs i j).2.1,subset_univ _⟩
    change dim i j<p+G*d
    omega
  · rintro ⟨q,y⟩ ⟨i,t,ht,hz,eq,hdir⟩
    obtain ⟨j,x,hx,hval⟩ := hit i q t ht hz eq
    refine mem_iUnion₂.mpr ⟨entry ⟨i,j⟩,mem_range_self _,x,hx,?_⟩
    exact hval.trans (Prod.ext rfl hdir)

/-- The exceptional direction is selected after uniting the joint raw
charts. It avoids the entire represented set in the fiber over that raw. -/
theorem ae_direction_outside_images {S : Set (RealChartSpace p × (Fin G → Y))}
    (cover : smoothImagesIn S univ (fun k => k<p+G*d)) :
    ∀ᵐ q : RealChartSpace p,∀ (U : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → Y) (z : Fin G → RealChartSpace d),
      IsOpen U → z∈U → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈U,(q,φ w)∉S := by
  obtain ⟨C,c,props,hits⟩ := cover
  letI : Countable C := c.to_subtype
  let m (i : C) := i.val.1
  let O (i : C) := i.val.2.1
  let first (i : C) (t : RealChartSpace (m i)) := (i.val.2.2 t).1
  let second (i : C) (t : RealChartSpace (m i)) := (i.val.2.2 t).2
  have hall := ae_directionTupleFiberRegular m O first second (fun i => (props i.val i.property).1)
    (fun i => (props i.val i.property).2.2.1.fst.differentiableOn (by simp))
    (fun i => (props i.val i.property).2.2.1.snd.differentiableOn (by simp))
  filter_upwards [hall] with q hq
  intro U φ z openU hz hφ hi
  obtain ⟨w,hw,miss⟩ := hq U φ z openU hz hφ hi
  refine ⟨w,hw,fun bad => ?_⟩
  obtain ⟨e,he,t,ht,val⟩ := mem_iUnion₂.mp (hits bad)
  exact miss ⟨e,he⟩ t ht (congrArg Prod.fst val) (congrArg Prod.snd val)

/-- Countably many neighborhoods or registered material atlases share
one point of the test domain. -/
theorem ae_direction_outside_union {I : Type*} [Countable I]
    (S : I → Set (RealChartSpace p × (Fin G → Y)))
    (cover : ∀ i,smoothImagesIn (S i) univ (fun k => k<p+G*d)) :
    ∀ᵐ q : RealChartSpace p,∀ (U : Set (Fin G → RealChartSpace d))
      (φ : (Fin G → RealChartSpace d) → Fin G → Y) (z : Fin G → RealChartSpace d),
      IsOpen U → z∈U → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈U,∀ i,(q,φ w)∉S i := by
  filter_upwards [ae_direction_outside_images (d := d) (smoothImagesIn.iUnion (s := S) cover)] with q hq
  intro U φ z ho hz hφ hi
  obtain ⟨w,hw,avoid⟩ := hq U φ z ho hz hφ hi
  exact ⟨w,hw,fun i h => avoid (mem_iUnion.mpr ⟨i,h⟩)⟩

end Projection

private theorem matched_material_dimension {m n k b c l : ℕ} (hn : 100000 ≤ n) (hslots : 4*96+k=n)
    (hm : b ≤ n+1+n/20) (hp : l ≤ n/20)
    (h : m+4*((n-1)-(3*96+2*l))+4 ≤
      b+c+(4*(n-1)+4*96*(n-96))+k*((n-1)-4*96)+4*(96*((n-1)-3*96))+4*(2*96*96)) :
    m < n*(n-1)+c+4*(n-1-96*96) := by
  have hs : n-96=k+3*96 := by omega
  have ht : n-1-3*96=(n-1-4*96)+96 := by omega
  have ha : (n-1-4*96)+4*96=n-1 := by omega
  have he : 4*96*(n-96)+k*(n-1-4*96)+4*(96*(n-1-3*96))=n*(n-1) := by
    calc
      _ = (4*96+k)*((n-1-4*96)+4*96) := by rw [hs,ht]; ring
      _ = _ := by rw [hslots,ha]
  omega

private theorem cubicProjectionOfLocal {S T : Type*} [TopologicalSpace S] [HereditarilyLindelofSpace S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (active : Set S) (project : Set S → Set T) (fee : ℕ → Prop)
    (localCover : ∀ j : active, ∃ N : Set S, IsOpen N ∧ j.val ∈ N ∧ smoothImagesIn (project N) univ fee)
    (liftPoint : ∀ z ∈ project univ, ∃ s ∈ active, ∀ V : Set S, s ∈ V → z ∈ project V) :
    smoothImagesIn (project univ) univ fee := by
  choose V openV inside chart using localCover
  have covers : active ⊆ ⋃ j : active, V j := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,inside ⟨y,hy⟩⟩
  obtain ⟨L,c,sub⟩ := (HereditarilyLindelofSpace.isLindelof active).elim_countable_subcover V openV covers
  letI : Countable L := c.to_subtype
  have total : smoothImagesIn (⋃ i : L, project (V i.val)) univ fee :=
    smoothImagesIn.iUnion (s := fun i : L => project (V i.val)) (fun i => chart i.val)
  refine total.mono ?_ (Subset.rfl) (fun _ h => h)
  intro z hz
  obtain ⟨s,hs,grab⟩ := liftPoint z hz
  obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp (sub hs)
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,grab (V j) mem⟩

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

section Patch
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
local notation "D₄" => (n-1-96*96)
local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "RawDim" => Module.finrank ℝ Raw
local notation "Fee" k:arg => (k<RawDim+4*D₄)

/-- Projection of genuine four-direction failures on a subset of a
single material chart. The second reading comes from the same raw
tuple and the same material mark. -/
def MaterialKernelPatch.projectedFailures
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (planes : Fin 4 → Submodule ℝ Cov)
    (R : (i : Fin 4) → Basis (Fin 96) ℝ (planes i)) (N : Set (Axes P piv planes))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Set (Parameter×Directions) :=
  {r | ∃ s∈N,∃ hq : (r.1,s.1.1)∈P.rawSource,
    (P.rawRead (r.1,s.1.1)).2=s.1.2 ∧ P.geometricFourFailure b piv planes R r.1 s hq imm ∧
      (fun i => realRowCoordinates Cov (movingCubicDirection piv planes s.2 i))=r.2}

/-- Every actual failure near an eligible four-frame center belongs
to one of countably many joint charts with the claimed strict dimension. -/
theorem MaterialKernelPatch.original_four_projection
    (tail : 6400*(2048+1)≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (planes : Fin 4 → Submodule ℝ Cov)
    (R : (i : Fin 4) → Basis (Fin 96) ℝ (planes i)) (pick : Fin 2 ↪ Fin 96)
    (p₀ : Parameter×ChartSpace) (h₀ : p₀∈P.rawSource) (a₀ : FourCubicAxes piv planes) :
    let s₀ : Axes P piv planes := ((p₀.2,(P.rawRead p₀).2),a₀)
    let hb := P.within_support (materialRawDecode (n := n) p₀.1,p₀.2) h₀
    let W₀ := Forms b P s₀.1
    let C₀ := P.cubicCompression b p₀.1 s₀.1 hb imm
    let dirs := movingCubicDirection piv planes a₀
    let bs := movingCubicRight piv planes R a₀
    (∀ i,Submodule.span ℝ (range (bs i))=rightAt W₀ C₀ (dirs i)) →
    LinearIndependent ℝ (fun j : FourCubicIndex 96 => (W₀.subtype.flip (dirs j.1)).flip (bs j.1 j.2)) →
    ∃ N : Set (Axes P piv planes),IsOpen N ∧ s₀∈N ∧
      smoothImagesIn (P.projectedFailures b piv planes R N imm) univ (fun k => Fee k) := by
  intro s₀ hb W₀ C₀ dirs bs right mixed
  let U := P.support ×ˢ (univ : Set (Velocities P))
  let S := Axes P piv planes
  let U' : Set S := U ×ˢ univ
  have maps : MapsTo (Prod.fst : S → Point P) U' U := fun _ hs => hs.1
  obtain ⟨openU,hT,hβ,hmask,_⟩ := P.cubic_inputs b hf hflag hsite
  obtain ⟨openΩ,hF,epi⟩ := P.raw_submersion
  obtain ⟨dimX,dimW,_,dimK,dimGraph,dimMark⟩ := P.cubic_dimensions b g geom s₀.1 hb (imm _)
  let coord := P.cubicCoord (by omega) dimK
  have graph := P.p03_kernel_graph b p₀.1 s₀.1 h₀ imm coord
  have inj : Injective (materialCubicForm (P.cubicOperator b s₀.1)) := P.materialForm_injective b s₀.1 hb
  let T' := fun s : S => P.cubicOperator b s.1
  let β' := fun s : S => P.cubicBeta s.1
  let mask' := fun s : S => P.cubicMask s.1
  have hslots : 4*96+(n-4*96)=n := by omega
  obtain ⟨N,I,c,m',V,g',openN,here,_,charts,cover⟩ :=
    actual_moving_material_cubic_incidence piv planes R pick T' Prod.snd β' mask' dimX dimW hslots
      U' (openU.prod isOpen_univ) (hT.comp contDiff_fst.contDiffOn maps) contDiff_snd.contDiffOn
      (fun j => (hβ j).comp contDiff_fst.contDiffOn maps) (fun j => (hmask j).comp contDiff_fst.contDiffOn maps)
      (originalGrassmannProjection (Split P) coord) s₀ ⟨⟨hb,mem_univ _⟩,mem_univ _⟩ C₀
      (originalGrassmannSection (Split P) coord (P.rawRead p₀).1) inj
      (originalGrassmannSection_projection (Split P) coord (P.rawRead p₀).1) graph right mixed
      (n/20) ((31*n+9)/10) (n/20)
  letI : Countable I := c
  let mark := fun i t => (g' i t).1.1.1
  let γ := fun i t => (originalGrassmannReadout (Split P) coord (g' i t).2,(g' i t).1.1.2)
  let dir := fun i t j => realRowCoordinates Cov (movingCubicDirection piv planes (g' i t).1.2 j)
  have hm (i) : ContDiffOn ℝ ∞ (mark i) (V i) := (charts i).2.1.fst.fst.fst
  have hγ (i) : ContDiffOn ℝ ∞ (γ i) (V i) :=
    ((originalGrassmannReadout_smooth (Split P) coord).comp_contDiffOn (charts i).2.1.snd).prodMk
      (charts i).2.1.fst.fst.snd
  have hd (i) : ContDiffOn ℝ ∞ (dir i) (V i) := contDiffOn_pi.mpr fun j =>
    (movingCubicDirection_smooth piv planes j).comp_contDiffOn (charts i).2.1.fst.snd
  have hdim : finrank ℝ S=finrank ℝ ChartSpace+finrank ℝ (Velocities P)+(4*(n-1)+4*96*(n-96)) := by
    change finrank ℝ ((ChartSpace×Velocities P)×FourCubicAxes piv planes)=_
    rw [Module.finrank_prod,Module.finrank_prod,fourCubicAxes_dimension piv planes R dimX]
  have hfee (i) : m' i<finrank ℝ (((ModelKer P) →L[ℝ] (ModelKer P)ᗮ)×Velocities P)+4*D₄ := by
    rw [Module.finrank_prod,dimGraph]
    apply matched_material_dimension (by omega) hslots dimMark.le (le_refl (n/20))
    have h := (charts i).2.2
    rwa [hdim] at h
  have joint := matchingDirections_charts (p := RawDim) (d := D₄)
    m' V mark γ dir P.rawSource openΩ P.rawRead hF epi
    hfee (fun i => (charts i).1) hm hγ hd
  refine ⟨N,openN,here,joint.mono ?_ (Subset.rfl) (fun _ h => h)⟩
  rintro ⟨q,y⟩ ⟨s,hs,hΩ,second,hfail,eqy⟩
  let supp := P.within_support (materialRawDecode (n := n) q,s.1.1) hΩ
  have regs := P.cubic_active_register b g tail hf hκ geom floor numeric sw K O η installed s.1 supp
  obtain ⟨hr,hmix,hleft,hSchur,allbad⟩ := hfail
  obtain ⟨hM,hGr,hR,hI,⟨L,hL⟩,region,v,hv,hp,hσ,hgen,budget,erase,bad⟩ :=
    P.actual_bad_sample b piv planes R coord q s hΩ imm regs hr hmix hleft hSchur allbad
  let slope := (P.rawRead (q,s.1.1)).1
  obtain ⟨i,t,ht,hout⟩ := cover s hs (P.cubicCompression b q s.1 supp imm)
    (originalGrassmannSection (Split P) coord slope) hM (originalGrassmannSection_projection (Split P) coord slope)
    hGr hR hI L hL region v hv hp hσ hgen budget erase bad
  have emark : mark i t=s.1.1 := congrArg (fun z => z.1.1.1) hout
  have eγ : γ i t=(slope,s.1.2) := by simp only [γ,hout,originalGrassmannSection_readout]
  have edir : dir i t=fun j => realRowCoordinates Cov (movingCubicDirection piv planes s.2 j) := by
    simp only [dir,hout]
  refine ⟨i,t,ht,emark.symm ▸ hΩ,?_,edir.trans eqy⟩
  rw [emark,eγ]
  exact Prod.ext rfl second

/-- All centers belonging to the same choice of right-plane coordinates
are covered together. The material mark, second values, direction and
basis vectors are coordinates of one Lindelöf space. -/
theorem MaterialKernelPatch.all_four_projection
    (tail : 6400*(2048+1)≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (piv : Fin 4 → CubicWitnessPivot Cov ℝ) (planes : Fin 4 → Submodule ℝ Cov)
    (R : (i : Fin 4) → Basis (Fin 96) ℝ (planes i)) (pick : Fin 2 ↪ Fin 96) :
    smoothImagesIn (P.projectedFailures b piv planes R univ imm) univ (fun k => Fee k) := by
  let active : Set (Axes P piv planes) := {s | ∃ q : Parameter,∃ hq : (q,s.1.1)∈P.rawSource,
    (P.rawRead (q,s.1.1)).2=s.1.2 ∧ P.geometricFourFailure b piv planes R q s hq imm}
  have localCover (j : active) : ∃ N : Set (Axes P piv planes),IsOpen N ∧ j.val∈N ∧
      smoothImagesIn (P.projectedFailures b piv planes R N imm) univ (fun k => Fee k) := by
    obtain ⟨⟨⟨x,v⟩,axes⟩,q,hq,eq,fail⟩ := j
    change (P.rawRead (q,x)).2=v at eq
    subst v
    obtain ⟨sp,mixed,_⟩ := fail
    exact P.original_four_projection b g tail imm hf hflag hsite hκ geom floor numeric sw K O η installed
      piv planes R pick (q,x) hq axes sp mixed
  refine cubicProjectionOfLocal active (fun N => P.projectedFailures b piv planes R N imm)
    (fun k => Fee k) localCover ?_
  rintro ⟨q,y⟩ ⟨s,_,hq,readSecond,fail,dir⟩
  exact ⟨s,⟨q,hq,readSecond,fail⟩,fun _ inside => ⟨s,inside,hq,readSecond,fail,dir⟩⟩

end Patch

#print axioms matchingDirections_charts
#print axioms ae_direction_outside_union
#print axioms MaterialKernelPatch.original_four_projection
#print axioms MaterialKernelPatch.all_four_projection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
