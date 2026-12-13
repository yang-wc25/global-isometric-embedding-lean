import CriticalEmbedding.Coefficients.NativeMovingStressMarks
import CriticalEmbedding.Coefficients.NativeCompactStressMarks
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability

/-! Compactness of all original unit stresses on one closed raw
parameter ball, and persistence there of a finite cover selected at
the central parameter. -/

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

private theorem compact_over_parameter_ball {T X Y : Type*} [MetricSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (p : Y → T) (cont : Continuous p) (foot : Y → X)
    (K : Set Y) (q : T) (window : ∀ x : X,∃ (O : Set (T×X)) (S : Set Y),IsOpen O ∧ (q,x)∈O ∧
      IsCompact S ∧ S⊆K ∧ ∀ y∈K,(p y,foot y)∈O → y∈S) :
    ∃ r : ℝ,0<r ∧ IsCompact (K∩p ⁻¹' Metric.closedBall q r) := by
  classical
  choose O S openO center compactS inK cover using window
  let atQ (x : X) := (fun x' : X => (q,x')) ⁻¹' O x
  obtain ⟨s,finiteCover⟩ := isCompact_univ.elim_finite_subcover atQ
    (fun x => (openO x).preimage ((continuous_const (y:=q)).prodMk continuous_id))
    (fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  let valid := ⋃ i : s,O i.val
  have ov : IsOpen valid := isOpen_iUnion fun i : s => openO i.val
  have atBase (_ : Unit) (x : X) (_ : x∈(univ:Set X)) : (q,x)∈valid := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (finiteCover (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  obtain ⟨r,hr,ball⟩ := CriticalEmbedding.Coefficients.Continuation.compactChartParameterNeighborhood (univ : Set X) isCompact_univ (fun _ : Unit => valid) (fun _ => ov) q atBase
  let bound := ⋃ i : s,S i.val
  have compact : IsCompact bound := isCompact_iUnion fun i : s => compactS i.val
  have eq : K∩p ⁻¹' Metric.closedBall q r=bound∩p ⁻¹' Metric.closedBall q r := by
    ext y
    constructor
    · rintro ⟨member,hp⟩
      obtain ⟨i,h⟩ := mem_iUnion.mp (ball () (show (p y,foot y)∈Metric.closedBall q r ×ˢ (univ:Set X) from ⟨hp,mem_univ _⟩))
      exact ⟨mem_iUnion.mpr ⟨i,cover i.val y member h⟩,hp⟩
    · rintro ⟨h,hp⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨inK i.val hi,hp⟩
  refine ⟨r,hr,?_⟩
  rw [eq]
  exact compact.inter_right (Metric.isClosed_closedBall.preimage cont)

private theorem smaller_ball_for_open_shell {T Y : Type*} [MetricSpace T] [TopologicalSpace Y]
    (p : Y → T) (cont : Continuous p) (K : Set Y) (q : T) (r : ℝ) (hr : 0<r)
    (compact : IsCompact (K∩p ⁻¹' Metric.closedBall q r)) (V : Set Y) (openV : IsOpen V)
    (contains : ∀ y∈K,p y=q → y∈V) :
    ∃ s : ℝ,0<s ∧ s≤r ∧ K∩p ⁻¹' Metric.closedBall q s⊆V := by
  let bad := p '' ((K∩p ⁻¹' Metric.closedBall q r)∩Vᶜ)
  have closed : IsClosed bad := ((compact.inter_right openV.isClosed_compl).image cont).isClosed
  have out : q∉bad := by
    rintro ⟨y,⟨h,absent⟩,eq⟩
    exact absent (contains y h.1 eq)
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  let s := min r (a/2)
  refine ⟨s,lt_min hr (half_pos ha),min_le_left _ _,?_⟩
  rintro y ⟨hy,hp⟩
  by_contra outside
  have old := Metric.closedBall_subset_closedBall (min_le_left r (a/2)) hp
  have good := hb (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right r (a/2)) (half_lt_self ha)) hp)
  exact good ⟨y,⟨⟨hy,old⟩,outside⟩,rfl⟩

section FiniteWindow

private theorem finite_window_of_compact_near {T Y J : Type*}
    [MetricSpace T] [TopologicalSpace Y] (p : Y → T) (cp : Continuous p)
    (K : Set Y) (q : T) (hK : ∃ d : ℝ,0<d ∧ IsCompact (K∩p ⁻¹' Metric.closedBall q d))
    (V : J → Set Y) (openV : ∀ i,IsOpen (V i)) (cover : ∀ y∈K,p y=q → ∃ i,y∈V i) :
    ∃ (s : Finset J) (r : ℝ),0<r ∧ ∀ y∈K,p y∈Metric.closedBall q r → ∃ i∈s,y∈V i := by
  classical
  obtain ⟨distance,hd,compact⟩ := hK
  let S := (K∩p ⁻¹' Metric.closedBall q distance)∩p ⁻¹' ({q}:Set T)
  have compactS : IsCompact S := compact.inter_right (isClosed_singleton.preimage cp)
  obtain ⟨s,win⟩ := compactS.elim_finite_subcover V openV (fun y hy => mem_iUnion.mpr (cover y hy.1.1 hy.2))
  let W := ⋃ i∈s,V i
  have openW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => openV i
  have center (y : Y) (hk : y∈K) (eq : p y=q) : y∈W := by
    have hb : p y∈Metric.closedBall q distance := by rw [eq]; exact Metric.mem_closedBall_self hd.le
    exact win ⟨⟨hk,hb⟩,eq⟩
  obtain ⟨r,hr,_,small⟩ := smaller_ball_for_open_shell p cp K q distance hd compact W openW center
  refine ⟨s,r,hr,?_⟩
  intro y hy hq
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (small ⟨hy,hq⟩)
  exact ⟨i,hi,hit⟩

end FiniteWindow

/- The transported map of numerical stresses is a linear equivalence.
Its underlying equivalence is the original one, including its chosen
coordinate order. This comparison takes place before specialization. -/
private theorem unitFrame_linear {V A B K : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid K] [Module ℝ K]
    (enc : A ≃ₗ[ℝ] V) (e : A ≃ₗ[ℝ] B) (native : B ≃ₗ[ℝ] K) :
    ∃ L : V ≃ₗ[ℝ] K,
      enc.toEquiv.symm.trans (e.toEquiv.trans native.toEquiv) = L.toEquiv :=
  ⟨enc.symm.trans (e.trans native),rfl⟩

-- Work in the fiber over the given mark before inserting its tensor
-- into the total space. The two concrete maps use this same frame.
private theorem unitFrame_zero {V H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Submodule ℝ H) (frame : V ≃ S)
    (linear : ∃ L : V ≃ₗ[ℝ] S, frame = L.toEquiv) :
    (frame 0).val = 0 := by
  obtain ⟨L,rfl⟩ := linear
  exact congrArg Subtype.val (map_zero L)

private theorem unitFrame_energy {V H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Submodule ℝ H) (frame : V ≃ S)
    (linear : ∃ L : V ≃ₗ[ℝ] S, frame = L.toEquiv)
    (pair : H →L[ℝ] H →L[ℝ] ℝ) (pos : ∀ u, u ≠ 0 → 0 < pair u u) :
    let energy := fun v => pair (frame v).val (frame v).val
    (∀ v, v ≠ 0 → 0 < energy v) ∧ ∀ v (r : ℝ), energy (r • v) = r*r*energy v := by
  obtain ⟨L,rfl⟩ := linear
  exact stress_energy_reindex L pair pos

-- Transfer the two scalar laws through the tensor projection before
-- instantiating the dependent mark and its concrete stress kernel.
private theorem unitFrame_read_energy {T V Y D₀ H : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Submodule ℝ H) (frame : V ≃ S)
    (linear : ∃ L : V ≃ₗ[ℝ] S, frame = L.toEquiv)
    (pair : H →L[ℝ] H →L[ℝ] ℝ) (pos : ∀ u, u ≠ 0 → 0 < pair u u)
    (pack : T × V → Y) (t : T) (read : Y → D₀) (place : H → D₀)
    (display : ∀ v, read (pack (t,v)) = place (frame v).val)
    (diagonal : D₀ → ℝ) (value : ∀ z, diagonal (place z) = pair z z) :
    let energy := fun v => diagonal (read (pack (t,v)))
    (∀ v, v ≠ 0 → 0 < energy v) ∧ ∀ v (r : ℝ), energy (r • v) = r*r*energy v := by
  intro energy
  have same : energy = fun v => pair (frame v).val (frame v).val :=
    funext fun v => (congrArg diagonal (display v)).trans (value _)
  rw [same]
  exact unitFrame_energy S frame linear pair pos

private theorem unitFrame_read_zero {T V Y D₀ H : Type*}
    [Zero V] [Zero H] (pack : T × V → Y) (t : T)
    (read : Y → D₀) (place : H → D₀) (value : V → H)
    (display : ∀ v, read (pack (t,v)) = place (value v))
    (hz : value 0 = 0) (vanish : D₀ → Prop) (zero : vanish (place 0)) :
    vanish (read (pack (t,0))) := by
  rw [display, hz]
  exact zero

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Marks" => PaidMark n M lo hi

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

/-- This unit condition uses the prescribed stress metric at the actual
base of the moving tensor. -/
def movingUnitStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) :
    Set (MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B) :=
  {y | stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd=1}

section MaterialPatchProofs

-- Keep the unused-variable check from traversing the full shared
-- kernel chart once per section parameter.
set_option linter.unusedSectionVars false
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance compactMovingFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation:max "MoveEquivAt" q:arg a:arg ha:arg p:arg x:arg hx:arg imm:arg =>
  ((P.graphFrameEquiv b q a ha imm).symm.trans
    (P.graphFrameEquiv b p x hx imm))

local notation:max "NativeAt" x:arg => sprayMark ord (μ x)
local notation:max "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "Place" t:arg => ((t).1,sprayMark ord (μ ((t).2)))

local notation:max "KernelAt" p:arg x:arg =>
  chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius B
    (materialRawDecode (n:=n) p) (NativeAt x)

/-- Linearity of the actual tensor equivalence, also when the raw
parameter changes. The target is the whole original stress kernel. -/
theorem MaterialKernelPatch.markTensorEquiv_linear
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ∃ L : Coords q a ha imm ≃ₗ[ℝ] ↥(KernelAt p x),
      P.markTensorEquiv b q a ha p x hx imm = L.toEquiv :=
  unitFrame_linear (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker)
    (MoveEquivAt q a ha p x hx imm) (P.intrinsicStressAtMark b p x hx imm)

set_option maxHeartbeats 620000 in
private theorem MaterialKernelPatch.markTensorEquiv_zero
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (P.markTensorEquiv b q a ha p x hx imm 0).val = 0 :=
  unitFrame_zero (V:=Coords q a ha imm) (H:=Old (NativeAt x).1)
    (KernelAt p x) (P.markTensorEquiv b q a ha p x hx imm)
    (P.markTensorEquiv_linear b q a ha p x hx imm)

-- Read a packed tensor in the total space, so comparing fibers never
-- requires reducing an entire moving mark under the zero instance.
-- It suffices to unpack the moving and fixed marks. Both sides
-- already contain the same tensor equivalence on the same fiber.
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
set_option backward.isDefEq.respectTransparency true
local notation "UnitTensor" => TotalSpace (SymmetricSquare Model) (fun u : M => Old u)

set_option maxHeartbeats 620000 in
private theorem MaterialKernelPatch.moving_tensor_at
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : P.rawSource) (v : Coords q a ha imm) :
    (P.movingStressMarkMap b q a ha imm (t,v)).val.2.1 =
      TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (NativeAt t.val.2).1
        (P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm v).val := by
  rfl

set_option maxHeartbeats 620000 in
private theorem MaterialKernelPatch.fixed_tensor_at
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (t : {x : ChartSpace // (q,x)∈P.rawSource}) (v : Coords q a ha imm) :
    (P.originalStressMarkMap b q a ha imm (t,v)).val.1 =
      TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (NativeAt t.val).1
        (P.markTensorEquiv b q a ha q t.val t.property imm v).val := by
  rfl

-- Record the zero test on the tensor total space before it depends
-- on the kernel chart. Neither coordinate map needs to be unfolded.
private abbrev tensorVanishing (z : UnitTensor) : Prop := z.snd = 0

private theorem tensorVanishing_zero (x : M) :
    tensorVanishing (n := n) (M := M)
      (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) x 0) := rfl

attribute [local irreducible] MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.originalStressMarkMap

set_option maxHeartbeats 620000 in
/-- The zero numerical coefficient gives the zero tensor at this
very moving mark, independently of the metric chosen for the shell. -/
theorem MaterialKernelPatch.movingStressMarkMap_zero
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : P.rawSource) :
    (tensorVanishing (n:=n) (M:=M)) (P.movingStressMarkMap b q a ha imm (t,0)).val.2.1 :=
  unitFrame_read_zero (H:=Old (NativeAt t.val.2).1)
    (P.movingStressMarkMap b q a ha imm) t (fun y : Moving => y.val.2.1)
    (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (NativeAt t.val.2).1)
    (fun v => (P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm v).val)
    (P.moving_tensor_at b q a ha imm t)
    (P.markTensorEquiv_zero b q a ha t.val.1 t.val.2 t.property imm)
    (tensorVanishing (n:=n) (M:=M)) (tensorVanishing_zero _)

set_option maxHeartbeats 620000 in
/-- At fixed raw parameter the same map sends zero to zero. -/
theorem MaterialKernelPatch.originalStressMarkMap_zero
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (t : {x : ChartSpace // (q,x)∈P.rawSource}) :
    (tensorVanishing (n:=n) (M:=M)) (P.originalStressMarkMap b q a ha imm (t,0)).val.1 :=
  unitFrame_read_zero (H:=Old (NativeAt t.val).1)
    (P.originalStressMarkMap b q a ha imm) t (fun y => y.val.1)
    (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (NativeAt t.val).1)
    (fun v => (P.markTensorEquiv b q a ha q t.val t.property imm v).val)
    (P.fixed_tensor_at b q a ha imm t)
    (P.markTensorEquiv_zero b q a ha q t.val t.property imm)
    (tensorVanishing (n:=n) (M:=M)) (tensorVanishing_zero _)

-- Read positivity in a single fiber, before inserting any
-- field of charts. Use the same pairing for the whole diagonal.
private def unitTensorEnergy (v : UnitTensor) : ℝ :=
  stressMetricForm g v.proj v.snd v.snd

private theorem unitTensorEnergy_mk (x : M) (v : Old x) :
    unitTensorEnergy g (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) x v) =
      stressMetricCLM g x v v :=
  (stressMetricCLM_apply g x v v).symm

private theorem unitTensorEnergy_pos (x : M) (v : Old x) (nz : v ≠ 0) :
    0 < stressMetricCLM g x v v := by
  rw [stressMetricCLM_apply]
  exact stressMetricForm_pos g x v nz

set_option maxHeartbeats 800000 in
private theorem MaterialKernelPatch.moving_unit_tensor_coordinates (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (t : P.rawSource) :
    let energy (v : Coords q a ha imm) := (fun y : Moving =>
      unitTensorEnergy g y.val.2.1) (P.movingStressMarkMap b q a ha imm (t,v))
    (∀ v,v≠0 → 0<energy v) ∧ ∀ v (r : ℝ),energy (r • v)=r*r*energy v :=
  unitFrame_read_energy (V:=Coords q a ha imm) (H:=Old (NativeAt t.val.2).1)
    (KernelAt t.val.1 t.val.2)
    (P.markTensorEquiv b q a ha t.val.1 t.val.2 t.property imm)
    (P.markTensorEquiv_linear b q a ha t.val.1 t.val.2 t.property imm)
    (stressMetricCLM g (NativeAt t.val.2).1) (unitTensorEnergy_pos g (NativeAt t.val.2).1)
    (P.movingStressMarkMap b q a ha imm) t (fun y : Moving => y.val.2.1)
    (TotalSpace.mk' (SymmetricSquare Model) (E:=fun u : M => Old u) (NativeAt t.val.2).1)
    (P.moving_tensor_at b q a ha imm t)
    (unitTensorEnergy g) (unitTensorEnergy_mk g (NativeAt t.val.2).1)

include b in
set_option maxHeartbeats 900000 in
/-- One compact subset of the moving shell contains every original unit
stress above a neighborhood of the selected pair of rotation and mark. -/
theorem MaterialKernelPatch.compact_moving_unit_window (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    ∃ (O : Set (Parameter×Marks)) (S : Set Moving),IsOpen O ∧ (q,NativeAt a)∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,Foot y∈O → y∈S := by
  intro K
  have si : LocalMarkSectionAt (id : Parameter → Parameter) q :=
    ⟨id,continuousAt_id,rfl,Filter.Eventually.of_forall fun _ => rfl⟩
  have sm := P.original_mark_section a (P.within_support (materialRawDecode (n := n) q,a) ha)
  let energy (y : Moving) := unitTensorEnergy g y.val.2.1
  have ec : Continuous energy := (originalStressEnergy_continuous g).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  exact fixed_unit_window_of_section P.raw_submersion.1 (q,a) ha
    (Prod.map (id : Parameter → Parameter) (fun x : ChartSpace => NativeAt x))
    (fun y : Moving => Foot y) (si.prod sm)
    (P.movingStressMarkMap b q a ha imm) (P.movingStressMarkMap_continuous b q a ha imm)
    energy ec (P.moving_unit_tensor_coordinates b g q a ha imm)
    (fun t y hit => ⟨P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor y.val.2.1),
      P.movingStressMarkMap_decode b q a ha imm t y hit⟩)

end MaterialPatchProofs

local notation:max "MovingAt" r:arg field:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) r field

/-- All nearby physical unit stresses lie in one compact original total
space. The moving fibers need not be identified across different marks. -/
theorem movingUnitStressMarks_compact_near
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    ∃ r : ℝ,0<r ∧ IsCompact (K ∩ (fun y => y.val.1) ⁻¹' Metric.closedBall q r) := by
  intro K
  obtain ⟨centers,U,μ,L,count,chart,_,covers,_⟩ := elected
  let p (y : MovingAt radius B) := y.val.1
  let foot (y : MovingAt radius B) : Marks := (y.val.2.1.proj,y.val.2.2)
  apply compact_over_parameter_ball p (continuous_fst.comp continuous_subtype_val) foot K q
  intro k
  obtain ⟨j,a,_,i,rfl,ha⟩ := covers k
  exact (chart j i).compact_moving_unit_window b g q a ha imm

/-- An open family covering the successively chosen central unit
stresses has a finite subfamily covering every unit stress of every
rotation on a single smaller closed ball. -/
theorem movingUnitStressMarks_finite_window
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : StressMarkRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) {J : Type*}
    (V : J → Set (MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B))
    (openV : ∀ i,IsOpen (V i)) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    (∀ y∈K,y.val.1=q → ∃ i,y∈V i) → ∃ (s : Finset J) (r : ℝ),0<r ∧
      ∀ y∈K,y.val.1∈Metric.closedBall q r → ∃ i∈s,y∈V i := by
  intro K cover
  exact finite_window_of_compact_near (fun y : MovingAt radius B => y.val.1)
    (continuous_fst.comp continuous_subtype_val) K q
    (movingUnitStressMarks_compact_near b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q elected)
    V openV cover

#print axioms MaterialKernelPatch.markTensorEquiv_linear
#print axioms MaterialKernelPatch.movingStressMarkMap_zero
#print axioms MaterialKernelPatch.originalStressMarkMap_zero
#print axioms MaterialKernelPatch.compact_moving_unit_window
#print axioms movingUnitStressMarks_compact_near
#print axioms movingUnitStressMarks_finite_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
