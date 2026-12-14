import CriticalEmbedding.Coefficients.NativeOrdinaryFrameCoordinates
import CriticalEmbedding.Coefficients.NativeOriginalMovingRows

/-! Apply the ordinary frame identities to the moving germ chosen at the reference mark. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section ReadCoordinates
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg sit:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) sit)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "ChartParam" => (Parameter × ChartSpace)
local notation "MarkCmp" c:arg hc:arg im:arg => AtCompression c.1 c.2 hc im
local notation "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b c.1 c.2 hc im
local notation "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt c.1 c.2) (P.within_support (materialRawDecode (n := n) c.1,c.2) hc)
local notation "MarkForms" c:arg => Forms b P (MarkAt c.1 c.2)
local notation "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

open SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

local notation "ColumnPair" => ((Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ)
local notation "Enc" c:arg h:arg im:arg => cubicKernelCoordinatesEquiv (MarkCmp c h im).ker

/-- The existing graph frame identifies the center kernel with every
admissible compression kernel. Together with the domain and normal
coordinate equivalences, center surjectivity forces surjectivity at the mark. -/
theorem MaterialKernelPatch.ordinary_compression_at_mark
    (p : ChartParam) (hp : p∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) :
    Surjective (MarkCmp p hp imm) := by
  let T₀ := (P.compression P.center).toLinearMap
  let e := P.normalCoord (P.center.2,(P.rawRead p).2) imm
  let J := e.toLinearMap.comp T₀
  have same : J.ker=T₀.ker := by
    apply Submodule.ext
    intro x
    change e (T₀ x)=0 ↔ T₀ x=0
    exact e.map_eq_zero_iff
  exact onto_of_same_kernel_dimension J (MarkCmp p hp imm)
    (P.formEquiv b (MarkAt p.1 p.2)
      (P.within_support (materialRawDecode (n := n) p.1,p.2) hp))
    ((LinearEquiv.ofEq _ _ same).trans (P.graphFrameEquiv b p.1 p.2 hp imm))
    (e.surjective.comp P.center_onto)

/-- Extend the original position and fast-covector matrices through the
entire reference time germ. The graph frame supplies compression surjectivity
at every admissible mark; the reference mark appoints its own tangent basis. -/
theorem MaterialKernelPatch.ordinary_moving_read_germ_with_frames_of_rows
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support _ hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ContDiffAt ℝ ∞ u y ∧ (∀ ν,ContDiffAt ℝ ∞ (fun z => v z ν) y) ∧
        (∀ j,ContDiffAt ℝ ∞ (fun z => l z j) y) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  intro model
  obtain ⟨u,v,l,fixed,«near»⟩ := moving
  let tab := P.ordinaryMaterialTables b c hc imm model (Prod.fst : ChartParam×T → ChartParam)
    names (fun y => normal y.1.2) u v l
  have identity (y : ChartParam×T) (hp : y.1∈P.rawSource) :=
    P.ordinaryMaterialTables_original b c hc imm model Prod.fst names (fun y : ChartParam×T => normal y.1.2)
      u v l y hp hf
  refine ⟨u,v,l,tab,?_,?_⟩
  · filter_upwards [fixed] with t ht
    refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
    have eq := identity (c,t) hc
    simpa only [tab,model,P.ordinaryMaterialBasis_center,P.varyingStressEquiv_self,
      LinearEquiv.apply_symm_apply,ht.1,ht.2.1,ht.2.2] using eq
  · have membership : ∀ᶠ y in 𝓝 (c,time),∃ h : y.1∈P.rawSource,Surjective (MarkCmp y.1 h imm) ∧
        ∀ i,v y i∈rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (u y) := by
      filter_upwards [«near»] with y props
      obtain ⟨hp,_,_,_,_,right,_,_⟩ := props
      exact ⟨hp,P.ordinary_compression_at_mark b y.1 hp imm,right⟩
    filter_upwards [«near»,eventually_eventually_nhds.mpr membership] with y props whole
    obtain ⟨hp,su,sv,sl,dim,rv,_,lv⟩ := props
    refine ⟨hp,identity y hp,dim,rv,lv,su,sv,sl,?_⟩
    intro β i k
    exact P.ordinaryMaterialTables_smoothAt b c hc imm model Prod.fst names (fun y : ChartParam×T => normal y.1.2)
      u v l href width spray hf hflag hsite hinner hsol gonto y hp contDiffAt_fst su sv sl whole β i k

/-- Compatibility interface for callers carrying a nearby compression witness. -/
theorem MaterialKernelPatch.ordinary_moving_read_germ_with_frames
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (onto : ∀ᶠ p in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support _ hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ContDiffAt ℝ ∞ u y ∧ (∀ ν,ContDiffAt ℝ ∞ (fun z => v z ν) y) ∧
        (∀ j,ContDiffAt ℝ ∞ (fun z => l z j) y) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  exact P.ordinary_moving_read_germ_with_frames_of_rows b c hc imm time ξ r₀ l₀
    moving basis names normal href width spray hf hflag hsite hinner hsol gonto

/-- The moving read germ with its compression condition discharged by the patch. -/
theorem MaterialKernelPatch.ordinary_moving_read_germ_of_rows
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support _ hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  intro model
  obtain ⟨u,v,l,tab,base,«near»⟩ := P.ordinary_moving_read_germ_with_frames_of_rows b c hc imm time ξ r₀ l₀
    moving basis names normal href width spray hf hflag hsite hinner hsol gonto
  refine ⟨u,v,l,tab,base,?_⟩
  filter_upwards [«near»] with y h
  obtain ⟨hp,eq,dim,vr,left,_,_,_,st⟩ := h
  exact ⟨hp,eq,dim,vr,left,st⟩

/-- Compatibility interface for the original moving read germ. -/
theorem MaterialKernelPatch.ordinary_moving_read_germ
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (time : T) (ξ : T → Cov) (r₀ : T → Fin 2 → Cov) (l₀ : T → Fin 2 → LeftSpace c hc imm)
    (moving : P.originalMovingRows b c hc imm time ξ r₀ l₀)
    (onto : ∀ᶠ p in 𝓝 c,∃ hp : p∈P.rawSource,Surjective (MarkCmp p hp imm))
    (basis : Basis (Fin n) ℝ (TangentSpace IM (μ c.2).1.1))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k)) :
    let model := basis.map (chart_tangent_equiv (P.material_source c.2 (P.within_support _ hc))).choose.toLinearEquiv
    ∃ (u : ChartParam×T → Cov) (v : ChartParam×T → Fin 2 → Cov)
      (l : ChartParam×T → Fin 2 → LeftSpace c hc imm) (tab : ChartParam×T → ColumnPair×ColumnPair),
      (∀ᶠ t in 𝓝 time,u (c,t)=ξ t ∧ v (c,t)=r₀ t ∧ l (c,t)=l₀ t ∧
        tab (c,t)=P.openedReadTables b c.1 c.2 hc imm names (normal c.2) basis (ξ t) (r₀ t) (l₀ t)) ∧
      ∀ᶠ y in 𝓝 (c,time),∃ hp : y.1∈P.rawSource,
        let e := P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 hp imm
        let left := fun i => (MarkRiesz y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))
        let coords := P.ordinaryMaterialBasis model y.1.2 (P.within_support _ hp)
        let ker := rightAt (MarkForms y.1) (MarkCmp y.1 hp imm) (u y)
        tab y=P.openedReadTables b y.1.1 y.1.2 hp imm names (normal y.1.2) coords (u y) (v y) left ∧
        finrank ℝ ker=finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
        (∀ i,v y i∈ker) ∧
        (∀ i η,packetPolarRow (n := n) (M := M) (μ y.1.2).1.1 ((MarkCot y.1 hp) (u y)) η
          ((MarkTensor y.1 hp imm) (e ((MarkRiesz c hc imm).symm (l y i)))).val=0) ∧
        ∀ β i k,ContDiffAt ℝ ∞ (fun w => ((tab w).1 β i k,(tab w).2 β i k)) y := by
  exact P.ordinary_moving_read_germ_of_rows b c hc imm time ξ r₀ l₀
    moving basis names normal href width spray hf hflag hsite hinner hsol gonto

end ReadCoordinates

#print axioms MaterialKernelPatch.ordinary_compression_at_mark
#print axioms MaterialKernelPatch.ordinary_moving_read_germ_with_frames_of_rows
#print axioms MaterialKernelPatch.ordinary_moving_read_germ_of_rows
#print axioms MaterialKernelPatch.ordinary_moving_read_germ_with_frames
#print axioms MaterialKernelPatch.ordinary_moving_read_germ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
