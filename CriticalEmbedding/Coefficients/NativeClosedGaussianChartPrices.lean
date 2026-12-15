import CriticalEmbedding.Coefficients.NativeGaussianChartGeometry
import CriticalEmbedding.Coefficients.NativeGaussianUniformRooms
import CriticalEmbedding.Coefficients.NativeGaussianUniformReaders

/-! A paid chart room retains its original readers, geometry, group and
compact parameter core on the closure.  Each covered parameter has full
physical rows. The same finite chart menu pays for all derivative orders. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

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
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ChartInstances

private local instance geometryFormAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
end ChartInstances

section GaussianPatches

open CriticalEmbedding.ThirdBatch06
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.nativeStressAtMark
  MaterialKernelPatch.physicalWeakReading MaterialKernelPatch.RawSignedProgram.floorAt
local notation:max "S" patchData:arg p:arg a:arg =>
  (a,Prod.snd (MaterialKernelPatch.rawRead (P:=patchData) (p,a)))
local notation:max "Cmp" patchData:arg p:arg a:arg ha:arg imm:arg =>
  MaterialKernelPatch.cubicCompression (b:=b) (P:=patchData) p (S patchData p a)
    (MaterialKernelPatch.within_support patchData (materialRawDecode (n:=n) p,a) ha) imm
local notation:max "Register" patchData:arg s:arg =>
  Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P:=patchData) s))
local notation:max "Forms" patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=b) (P:=patchData) s)

section JointFiniteRooms
set_option linter.unusedSectionVars false

open CriticalEmbedding.ThirdBatch06
attribute [local instance] geometryFormAddGroup

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (Prod.fst (Prod.fst (μ x))))
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (Prod.fst (Prod.fst (μ x))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (center : J → M)
  (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (center i)).source)

def ClosedGaussianChartRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x : M,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (O : Set (Moving radius B)) (κ : ℝ) (price : ℕ → ℝ) (bound geometry : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (X:=Cov) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
        (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X:=Cov) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ)
        (sign:=sign) (plane:=plane) (pivot:=originalMaterialPivot (X:=Cov) pivot) F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          (∀ k,prog.gaussianJetBounds Names (NB imm μ) (TC μ) k K (price k)) ∧
          (∀ w∈K,prog.originalReaderBoundAt w j bound) ∧
          (∀ i : J,prog.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) geometry) ∧
          ∀ y∈closure O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

def ClosedGaussianChartRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x : M,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (r κ : ℝ) (price : ℕ → ℝ) (bound geometry : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ IsCompact (closure (O i)) ∧
      ∃ (low : ℝ) (high : ℕ → ℝ) (cost : ℝ),κ≤low ∧ (∀ k,high k≤price k) ∧ cost≤bound ∧
      ClosedGaussianChartRoom
        b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
        ord radius B imm q sign (O i) low high cost geometry) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

variable {b «D» raw z m ρ sf θ d ds ε δ C code g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x : M,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {q p : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {order : ℕ}
  {r κ price bound sign : ℝ}

local notation:max "ChartRoom" sg:arg O:arg low:arg high:arg cap:arg geom:arg => PaidGaussianChartRoom
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg order O low high cap geom
local notation:max "ChartMenus" sg:arg geom:arg => FiniteGaussianChartRooms
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q p sg order r κ price bound geom
local notation:max "Closing" sg:arg O:arg low:arg high:arg cap:arg geom:arg => ClosedGaussianChartRoom
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg O low high cap geom
local notation:max "ClosedMenus" sg:arg cash:arg geom:arg => ClosedGaussianChartRooms
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q p sg r κ cash bound geom
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

/-- A boundary mark is represented in the very same compact core.
The held rows follow from the dimension of the patch; the reduced
physical compression comes from its program at this lifted parameter. -/
theorem PaidGaussianChartRoom.compact_and_full_at_closure
    {O : Set (Moving radius B)} {geometry : ℝ}
    (room : ChartRoom sign O κ price bound geometry) :
    IsCompact (closure O) ∧ ∀ y∈closure O,
      Surjective (Hold (y.val.2.1.proj,y.val.2.2)) ∧
      Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) radius B (materialRawDecode (n:=n) y.val.1) (y.val.2.1.proj,y.val.2.2)) := by
  classical
  refine Exists.elim room (fun μ r₀ => ?_)
  refine Exists.elim r₀ (fun P r₁ => ?_)
  refine Exists.elim r₁ (fun a r₂ => ?_)
  refine Exists.elim r₂ (fun ha r₃ => ?_)
  refine Exists.elim r₃ (fun onto r₄ => ?_)
  refine Exists.elim r₄ (fun τ r₅ => ?_)
  refine Exists.elim r₅ (fun plane r₆ => ?_)
  refine Exists.elim r₆ (fun pivot r₇ => ?_)
  have dim := r₇.1
  refine Exists.elim r₇.2 (fun F r₈ => ?_)
  refine Exists.elim r₈ (fun L r₉ => ?_)
  refine Exists.elim r₉ (fun j r₁₀ => ?_)
  refine Exists.elim r₁₀ (fun v r₁₁ => ?_)
  refine Exists.elim r₁₁ (fun K fields => ?_)
  have compact := fields.1
  have sub := fields.2.1
  have core := fields.2.2.1
  letI : T2Space (TotalSpace (SymmetricSquare Model) (fun x : M => Old x)) :=
    gaussian_bundle_totalSpace_t2
  obtain ⟨closed,lift⟩ := compact_mark_closure (P.movingStressMarkMap b q a ha imm)
    (P.movingStressMarkMap_continuous b q a ha imm) K compact (fun w hw => (core w hw).choose)
    O fields.2.2.2.2.2.2
  refine ⟨closed,?_⟩
  intro y hy
  obtain ⟨w,member,hit⟩ := lift y hy
  subst y
  let p₁ := w.1.val.1
  let u := w.1.val.2
  let s := (u,(P.rawRead (p₁,u)).2)
  let hs := P.within_support (materialRawDecode (n:=n) p₁,u) w.1.property
  have physical := L.physical (w.1.val,w.2) (sub member)
  have full := physical.choose_spec.2.2.2.2.choose
  refine ⟨P.held_onto_from_dimensions (b:=b) imm u hs,?_⟩
  intro z₁
  obtain ⟨Q,hQ⟩ := full (P.normalCoord s imm z₁)
  refine ⟨P.heldCoord u hs ((P.formEquiv b s hs).symm Q),?_⟩
  exact (P.normalCoord s imm).injective hQ

/-- The same sign and cover work at any point of the prescribed parameter ball. -/
theorem FiniteGaussianChartRooms.held_and_compression_of_cover {geometry : ℝ}
    (menu : ChartMenus sign geometry) {p' : Parameter} (nearby : p'∈Metric.closedBall p r)
    (k : PaidMark n M lo hi) :
    Surjective (Hold k) ∧ Surjective (materialCompression «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) radius B (materialRawDecode (n:=n) p') k) := by
  obtain ⟨y,unit,atP,atK⟩ := unit_moving_stress_above_mark b «D» raw z m ρ sf θ d ds ε δ C code
    g radius B imm p' k
  obtain ⟨count,O,funded,cover⟩ := menu
  obtain ⟨i,inRoom⟩ := cover y unit (by rw [atP]; exact nearby)
  obtain ⟨_,low,high,cost,_,_,_,room⟩ := funded i
  have closed := PaidGaussianChartRoom.compact_and_full_at_closure tensor center core₀ inChart room
  rw [←atK,←atP]
  exact closed.2 y (subset_closure inRoom)

theorem FiniteGaussianChartRooms.held_onto_of_cover {geometry : ℝ}
    (menu : ChartMenus sign geometry) (hr : 0≤r) (k : PaidMark n M lo hi) : Surjective (Hold k) :=
  (FiniteGaussianChartRooms.held_and_compression_of_cover tensor center core₀ inChart
    menu (p':=p) (Metric.mem_closedBall_self hr) k).1

/-- Fix the selected parameter before taking this compact fiber. -/
theorem FiniteGaussianChartRooms.compact_unit_marks_at_covered_parameter {geometry : ℝ}
    (menu : ChartMenus sign geometry) (p' : Parameter) (nearby : p'∈Metric.closedBall p r) :
    IsCompact (UnitAt radius B ∩ (fun y : Moving radius B => y.val.1) ⁻¹' {p'}) := by
  obtain ⟨count,O,funded,cover⟩ := menu
  have compact (i : Fin count) : IsCompact (closure (O i)) := by
    obtain ⟨_,low,high,cost,_,_,_,room⟩ := funded i
    exact (PaidGaussianChartRoom.compact_and_full_at_closure tensor center core₀ inChart room).1
  let energy (y : Moving radius B) := stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd
  have cont : Continuous energy := (originalStressEnergy_continuous g).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have unit : IsClosed (UnitAt radius B) := isClosed_eq cont (continuous_const (y:=(1:ℝ)))
  have fixed : IsClosed ((fun y : Moving radius B => y.val.1) ⁻¹' {p'}) :=
    isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  refine (isCompact_iUnion compact).of_isClosed_subset (unit.inter fixed) ?_
  intro y hy
  have atParameter : y.val.1=p' := hy.2
  obtain ⟨i,hit⟩ := cover y hy.1 (by rw [atParameter]; exact nearby)
  exact mem_iUnion.mpr ⟨i,subset_closure hit⟩

theorem FiniteGaussianChartRooms.compact_unit_marks_of_cover {geometry : ℝ}
    (menu : ChartMenus sign geometry) (hr : 0≤r) :
    IsCompact (UnitAt radius B ∩ (fun y : Moving radius B => y.val.1) ⁻¹' {p}) :=
  FiniteGaussianChartRooms.compact_unit_marks_at_covered_parameter tensor center core₀ inChart menu p
    (Metric.mem_closedBall_self hr)

private theorem reprice_chart_room
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {O : Set (Moving radius B)} {geometry : ℝ} (room : ChartRoom sign O κ price bound geometry) :
    IsCompact (closure O) ∧ ∃ cost : ℕ → ℝ,(∀ k,0<cost k) ∧
      Closing sign O κ cost bound geometry := by
  refine Exists.elim room (fun μ r₀ => ?_)
  refine Exists.elim r₀ (fun P r₁ => ?_)
  refine Exists.elim r₁ (fun a r₂ => ?_)
  refine Exists.elim r₂ (fun ha r₃ => ?_)
  refine Exists.elim r₃ (fun onto r₄ => ?_)
  refine Exists.elim r₄ (fun τ r₅ => ?_)
  refine Exists.elim r₅ (fun plane r₆ => ?_)
  refine Exists.elim r₆ (fun pivot r₇ => ?_)
  have dim := r₇.1
  refine Exists.elim r₇.2 (fun F r₈ => ?_)
  refine Exists.elim r₈ (fun L r₉ => ?_)
  refine Exists.elim r₉ (fun j r₁₀ => ?_)
  refine Exists.elim r₁₀ (fun v r₁₁ => ?_)
  refine Exists.elim r₁₁ (fun K fields => ?_)
  have compact := fields.1
  have sub := fields.2.1
  have core := fields.2.2.1
  letI : T2Space (TotalSpace (SymmetricSquare Model) (fun x : M => Old x)) :=
    gaussian_bundle_totalSpace_t2
  obtain ⟨closed,lift⟩ := compact_mark_closure (P.movingStressMarkMap b q a ha imm)
    (P.movingStressMarkMap_continuous b q a ha imm) K compact (fun w hw => (core w hw).choose)
    O fields.2.2.2.2.2.2
  obtain ⟨fees,_,positive,jets⟩ := L.compact_gaussian_jet_prices Names (NB imm μ) (TC μ)
    width spray hf hflag hsite hinner hsol gonto K compact sub
  exact ⟨closed,fees,positive,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,
    jets,fields.2.2.2.2.1,fields.2.2.2.2.2.1,lift⟩

/-- Reprice the same menu without changing its radius, lower bound, reader
norm or geometry. The original chart cores and lifts work for every order. -/
theorem FiniteGaussianChartRooms.closed_all_orders
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {geometry : ℝ} (menu : ChartMenus sign geometry) (hr : 0≤r) :
    ∃ cost : ℕ → ℝ,(∀ k,0<cost k) ∧
      ∀ budget : ℕ → ℝ,(∀ k,cost k≤budget k) → ClosedMenus sign budget geometry := by
  classical
  have gonto := FiniteGaussianChartRooms.held_onto_of_cover tensor center core₀ inChart menu hr
  obtain ⟨count,O,paid,cover⟩ := menu
  have buy (i : Fin count) :
      ∃ (low : ℝ) (high : ℕ → ℝ) (reader : ℝ),κ≤low ∧ (∀ k,0<high k) ∧ reader≤bound ∧
        IsCompact (closure (O i)) ∧ Closing sign (O i) low high reader geometry := by
    obtain ⟨_,low,_,reader,hl,_,hr₁,room⟩ := paid i
    obtain ⟨closed,fees,positive,inside⟩ := reprice_chart_room tensor center core₀ inChart
      width spray hf hflag hsite hinner hsol gonto room
    exact ⟨low,fees,reader,hl,positive,hr₁,closed,inside⟩
  choose low high reader hl pos cap closed keep using buy
  let total (k : ℕ) := 1 + ∑ i,high i k
  have positive (k : ℕ) : 0<total k :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (pos i k).le)
  refine ⟨total,positive,?_⟩
  intro budget upper
  refine ⟨count,O,?_,cover⟩
  intro i
  refine ⟨(paid i).1,closed i,low i,high i,reader i,hl i,?_,cap i,keep i⟩
  intro k
  have bound₁ : high i k ≤ ∑ j,high j k :=
    Finset.single_le_sum (f:=fun j => high j k) (fun j _ => (pos j k).le) (Finset.mem_univ i)
  exact (bound₁.trans (le_add_of_nonneg_left zero_le_one)).trans (upper k)

/-- The original one-order interface is obtained from the very same charts. -/
theorem ClosedGaussianChartRooms.at_order {budget : ℕ → ℝ} {geometry : ℝ}
    (menu : ClosedMenus sign budget geometry) (k : ℕ) :
    FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
      ord radius B imm q p sign k r κ (budget k) bound geometry := by
  obtain ⟨count,O,paid,cover⟩ := menu
  refine ⟨count,O,?_,cover⟩
  intro i
  have opened := (paid i).1
  refine Exists.elim (paid i).2.2 (fun low p₁ => ?_)
  refine Exists.elim p₁ (fun high p₂ => ?_)
  refine Exists.elim p₂ (fun reader facts => ?_)
  refine ⟨opened,low,high k,reader,facts.1,facts.2.1 k,facts.2.2.1,?_⟩
  refine Exists.elim facts.2.2.2 (fun μ r₀ => ?_)
  refine Exists.elim r₀ (fun P r₁ => ?_)
  refine Exists.elim r₁ (fun a r₂ => ?_)
  refine Exists.elim r₂ (fun ha r₃ => ?_)
  refine Exists.elim r₃ (fun onto r₄ => ?_)
  refine Exists.elim r₄ (fun τ r₅ => ?_)
  refine Exists.elim r₅ (fun plane r₆ => ?_)
  refine Exists.elim r₆ (fun pivot r₇ => ?_)
  have dim := r₇.1
  refine Exists.elim r₇.2 (fun F r₈ => ?_)
  refine Exists.elim r₈ (fun L r₉ => ?_)
  refine Exists.elim r₉ (fun j r₁₀ => ?_)
  refine Exists.elim r₁₀ (fun v r₁₁ => ?_)
  refine Exists.elim r₁₁ (fun K fields => ?_)
  have compact := fields.1
  have sub := fields.2.1
  have core := fields.2.2.1
  exact ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,
    fields.2.2.2.1 k,fields.2.2.2.2.1,fields.2.2.2.2.2.1,
    fun y hy => fields.2.2.2.2.2.2 y (subset_closure hy)⟩

private theorem signed_chart_prices (usable : ℝ → (ℕ → ℝ) → Prop)
    (buy : ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      ∃ cost : ℕ → ℝ,(∀ k,0<cost k) ∧
        ∀ budget : ℕ → ℝ,(∀ k,cost k≤budget k) → usable sg budget) :
    ∃ fees : ℕ → ℝ,Monotone fees ∧ (∀ k,0<fees k) ∧
      ∀ sg : ℝ,sg=1 ∨ sg= -1 → usable sg fees := by
  obtain ⟨p₁,h₁,use₁⟩ := buy 1 (Or.inl rfl)
  obtain ⟨p₂,_,use₂⟩ := buy (-1) (Or.inr rfl)
  let price (k : ℕ) := max (p₁ k) (p₂ k)
  have positive (k : ℕ) : 0<price k := (h₁ k).trans_le (le_max_left _ _)
  let fees (k : ℕ) := ∑ i ∈ Finset.range (k+1),price i
  have le (k : ℕ) : price k≤fees k :=
    Finset.single_le_sum (f:=price) (fun i _ => (positive i).le) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  refine ⟨fees,?_,fun k => (positive k).trans_le (le k),?_⟩
  · intro k l h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
      (fun i _ _ => (positive i).le)
  · intro sg hs
    rcases hs with rfl | rfl
    · exact use₁ fees (fun k => (le_max_left _ _).trans (le k))
    · exact use₂ fees (fun k => (le_max_right _ _).trans (le k))

/-- Buy both signs together from one finite chart menu per sign. -/
theorem finite_signed_chart_prices_all_orders
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {geometry : ℝ} (hr : 0≤r)
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 → ChartMenus sg geometry) :
    ∃ fees : ℕ → ℝ,Monotone fees ∧ (∀ k,0<fees k) ∧
      ∀ sg : ℝ,sg=1 ∨ sg= -1 → ClosedMenus sg fees geometry :=
  signed_chart_prices (fun sg fees => ClosedMenus sg fees geometry)
    (fun sg hs => FiniteGaussianChartRooms.closed_all_orders tensor center core₀ inChart
      width spray hf hflag hsite hinner hsol (menus sg hs) hr)

/-- Select the two signed chart menus using the actual successful unit
lifts. One reader value and one geometric price suffice for every order.
The lower bound and the radius still come from the original lifts. -/
theorem finite_signed_chart_prices_of_unit_success
    (closedCore : ∀ i,IsCompact (core₀ i)) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sg : ℝ,sg=1 ∨ sg= -1 →
      OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
        ord radius B imm q sg y) :
    ∃ (r₀ κ₀ reader geometry : ℝ) (price₀ : ℕ → ℝ),
      0<r₀ ∧ 0<κ₀ ∧ 0<reader ∧ 0<geometry ∧ Monotone price₀ ∧ (∀ k,0<price₀ k) ∧
      ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        ClosedGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
          ord radius B imm q p sg r₀ κ₀ price₀ reader geometry := by
  obtain ⟨r₀,κ₀,_,fees,hr,hκ,_,_,positive,readers⟩ := finite_signed_gaussian_reader_jets
    b «D» raw z m ρ sf θ d ds ε δ C code g href width radius B spray imm q p
    hf hflag hsite hinner hsol success
  have zero (sg : ℝ) (hs : sg=1 ∨ sg= -1) := ClosedGaussianReaderRooms.at_order (readers sg hs) 0
  obtain ⟨geometry,hG,menus⟩ := finite_signed_chart_geometry tensor center core₀ inChart closedCore zero
  obtain ⟨cost,mono,pos,closed⟩ := finite_signed_chart_prices_all_orders tensor center core₀ inChart
    width spray hf hflag hsite hinner hsol hr.le menus
  exact ⟨r₀,κ₀,fees 0,geometry,cost,hr,hκ,positive 0,hG,mono,pos,closed⟩

end JointFiniteRooms
end GaussianPatches

section ElectedHistory

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "IS" => (IM).prod 𝓘(ℝ,ℝ)
open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n:=n) q) y i

open Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
variable (χ : RetainedSite n («D».beforePulse+1) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Regular" B:arg q:arg imm:arg => OriginalRegularSignedGroupRotation b «D» raw z m
  ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation:max "Rotation" B:arg q:arg imm:arg => OriginalFourRotation b «D» raw z m
  ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q

local notation:max "Stable" B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  orderₚ radius₁ B imm q sign y
local notation:max "Signed" B:arg imm:arg q:arg sign:arg y:arg => SignedGaussianDirection (b := b) (imm := imm) (radius := radius₁)
  (B := B) (q := q) (sign := sign) (ord := orderₚ) y
local notation:max "Rooms" B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg κ:arg cap:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g orderₚ radius₁ B imm q p sign order r κ cap

/-- Preserve the original two parameters and all rotation data of one
draw. Every subsequently specified finite family of compact chart cores
has a common spectral floor and reader bound for both signs and every
derivative order. -/
theorem BufferedGaussianProgram.with_closed_chart_prices
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
  ∃ E : UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lowerₚ) (hi := upperₚ) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε,
    ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lowerₚ upperₚ⊆V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧ (∀ y∈V,∀ i,(∀ v,energyColumnOperator (B y i) v∈Nrm y.1) ∧ ‖B y i‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lowerₚ) (hi := upperₚ) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B,
        ∀ (extra : Parameter → Prop),(∀ᵐ p : Parameter,extra p) → ∀ U : Set Parameter,IsOpen U → 0∈U →
          ∃ q∈U,∃ p∈U,extra p ∧ Regular B p imm ∧ Rotation B p imm ∧
            (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p ∧
            MaterialPairRegular z (f := f) orderₚ radius₁ B p ∧
            (∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y) ∧
            (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
              (lo := lowerₚ) (hi := upperₚ) radius₁ B,y.val.1=p → y.val.2.1.snd≠0 →
              ∀ sign : ℝ,sign=1 ∨ sign= -1 → Signed B imm q sign y) ∧
            (∀ order : ℕ,∃ r κ cap : ℝ,0<r ∧ 0<κ ∧ 0<cap ∧
              ∀ sign : ℝ,sign=1 ∨ sign= -1 → Rooms B imm q p sign order r κ cap) ∧
            ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
              {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (center : J → M)
              (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt IM (center i)).source),
              (∀ i,IsCompact (core₀ i)) →
              ∃ (r κ reader geometry : ℝ) (price : ℕ → ℝ),
                0<r ∧ 0<κ ∧ 0<reader ∧ 0<geometry ∧ Monotone price ∧ (∀ k,0<price k) ∧
                ∀ sg : ℝ,sg=1 ∨ sg= -1 →
                  ClosedGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g
                    tensor center core₀ inChart orderₚ radius₁ B imm q p sg r κ price reader geometry := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := program
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU origin
  obtain ⟨q,hq,p,hp,test,regular,rotation,energy,reads,pair,stable,signs,menus⟩ :=
    pick extra ae U openU origin
  refine ⟨q,hq,p,hp,test,regular,rotation,energy,reads,pair,stable,signs,menus,?_⟩
  intro H normH ipH finiteH J fintypeJ tensor center core₀ inChart closedCore
  exact finite_signed_chart_prices_of_unit_success (b:=b) (g:=g) (q:=q) (p:=p)
    tensor center core₀ inChart
    closedCore href (materialPulseInterval 4).2.1 spray hf hflag hsite hinner hsol stable

end ElectedHistory

#print axioms ClosedGaussianChartRoom
#print axioms ClosedGaussianChartRooms
#print axioms PaidGaussianChartRoom.compact_and_full_at_closure
#print axioms FiniteGaussianChartRooms.held_and_compression_of_cover
#print axioms FiniteGaussianChartRooms.held_onto_of_cover
#print axioms FiniteGaussianChartRooms.compact_unit_marks_at_covered_parameter
#print axioms FiniteGaussianChartRooms.compact_unit_marks_of_cover
#print axioms FiniteGaussianChartRooms.closed_all_orders
#print axioms ClosedGaussianChartRooms.at_order
#print axioms finite_signed_chart_prices_all_orders
#print axioms finite_signed_chart_prices_of_unit_success
#print axioms BufferedGaussianProgram.with_closed_chart_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
