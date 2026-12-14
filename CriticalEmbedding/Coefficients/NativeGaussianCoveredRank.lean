import CriticalEmbedding.Coefficients.NativeRegularMaterialRank
import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms

/-! # Original unit stresses lift every physical mark

Every angle and physical pulse at every point carries a unit stress
for the installed held equations and compression. The successful
programs on these stresses therefore meet all marks. Their original
charts give rank and a nearby finite window before any room is bought.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01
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

/-- There is enough room to impose both sets of homogeneous equations
even when neither map is known to be onto. -/
private theorem unit_in_held_kernel {V W Z : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (A : V →ₗ[ℝ] W) (B : A.ker →ₗ[ℝ] Z)
    (dim : finrank ℝ W + finrank ℝ Z < finrank ℝ V)
    (S : LinearMap.BilinForm ℝ V) (positive : ∀ v : V,v ≠ 0 → 0<S v v) :
    ∃ u∈B.ker.map A.ker.subtype,S u u=1 := by
  have total := A.finrank_range_add_finrank_ker
  have rows : finrank ℝ A.range ≤ finrank ℝ W := A.range.finrank_le
  have nonzero : B.ker≠⊥ := by
    intro zero
    have injective : Injective B := LinearMap.ker_eq_bot.mp zero
    have small := LinearMap.finrank_le_finrank_of_injective (f:=B) injective
    omega
  obtain ⟨v,hv,nz⟩ := B.ker.ne_bot_iff.mp nonzero
  have n : v.val≠0 := fun h => nz (Subtype.ext h)
  let a := Real.sqrt (S v.val v.val)
  have ha : a≠0 := (Real.sqrt_pos.mpr (positive v.val n)).ne'
  have sq : a^2=S v.val v.val := Real.sq_sqrt (positive v.val n).le
  have member : v.val∈B.ker.map A.ker.subtype := ⟨v,hv,rfl⟩
  refine ⟨a⁻¹ • v.val,Submodule.smul_mem _ _ member,?_⟩
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [←sq]
  field_simp [ha]

/-- Compact models above individual marks suffice. First choose finitely many
models, then a finite cover of their common central slice. Remove the closed
projection of their uncovered pieces before choosing a radius. -/
private theorem finite_window_from_lifts {T X Y J : Type*}
    [MetricSpace T] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    (raw : Y → T) (cont : Continuous raw) (mark : Y → X) (K : Set Y) (p : T)
    (lifts : ∀ x : X,∃ (O : Set (T×X)) (S : Set Y),IsOpen O ∧ (p,x)∈O ∧ IsCompact S ∧
      S⊆K ∧ ∀ y∈K,(raw y,mark y)∈O → y∈S)
    (V : J → Set Y) (opened : ∀ j,IsOpen (V j))
    (cover : ∀ y∈K,raw y=p → ∃ j,y∈V j) :
    ∃ (s : Finset J) (r : ℝ),0<r ∧ ∀ y∈K,raw y∈Metric.closedBall p r → ∃ j∈s,y∈V j := by
  classical
  choose O S op hit cap sub contains using lifts
  let atP (x : X) := (fun z : X => (p,z)) ⁻¹' O x
  obtain ⟨t,allMarks⟩ := isCompact_univ.elim_finite_subcover atP
    (fun x => (op x).preimage ((continuous_const (y:=p)).prodMk continuous_id))
    (fun x _ => mem_iUnion.mpr ⟨x,hit x⟩)
  let cores := ⋃ i : t,S i.val
  have compact : IsCompact cores := isCompact_iUnion fun i : t => cap i.val
  have inside : cores ⊆ K := iUnion_subset fun i : t => sub i.val
  have central : IsCompact (cores ∩ raw ⁻¹' ({p} : Set T)) :=
    compact.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨s,covered⟩ := central.elim_finite_subcover V opened
    (fun y hy => mem_iUnion.mpr (cover y (inside hy.1) hy.2))
  let rooms := ⋃ j∈s,V j
  have opRooms : IsOpen rooms := isOpen_iUnion fun j => isOpen_iUnion fun _ => opened j
  let bad := raw '' (cores ∩ roomsᶜ)
  have closed : IsClosed bad := ((compact.inter_right opRooms.isClosed_compl).image cont).isClosed
  have good : p∉bad := by
    rintro ⟨y,⟨hy,out⟩,eq⟩
    exact out (covered ⟨hy,eq⟩)
  let safe : Set (T×X) := (⋃ i : t,O i.val) ∩ Prod.fst ⁻¹' badᶜ
  have opSafe : IsOpen safe :=
    (isOpen_iUnion fun i : t => op i.val).inter (closed.isOpen_compl.preimage continuous_fst)
  have center (_ : Unit) (x : X) (_ : x∈(univ : Set X)) : (p,x)∈safe := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (allMarks (mem_univ x))
    exact ⟨mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩,good⟩
  obtain ⟨r,hr,tube⟩ := compactChartParameterNeighborhood (univ : Set X) isCompact_univ
    (fun _ : Unit => safe) (fun _ => opSafe) p center
  refine ⟨s,r,hr,?_⟩
  intro y hy hp
  have ok : (raw y,mark y)∈safe := tube () ⟨hp,mem_univ _⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ok.1
  have belongs : y∈cores := mem_iUnion.mpr ⟨i,contains i.val y hy hi⟩
  suffices h : y∈rooms by
    obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp h
    exact ⟨j,hj,hit⟩
  by_contra miss
  exact ok.2 ⟨y,⟨belongs,miss⟩,rfl⟩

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
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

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
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B

include b in
/-- Every paid point, angle and pulse under the given parameter admits
a moving stress of unit energy for the prescribed metric. No rank or
genericity of this parameter is assumed. -/
theorem unit_moving_stress_above_mark (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (p : Parameter) (k : PaidMark n M lo hi) :
    ∃ y∈UnitAt radius B,y.val.1=p ∧ (y.val.2.1.proj,y.val.2.2)=k := by
  have normal : finrank ℝ (Nrm k.1)=n-1 :=
    referenceHorizontalNormal_finrank (I:=IM) (n:=n) f (by simp [CriticalEmbedding.E]) _ (imm _)
  have old : finrank ℝ (Old k.1)=(n+1).choose 2 :=
    (originalStressCoordinates (I:=IM) b (mem_extChartAt_source (I:=IM) k.1)).finrank_eq.trans (by simp)
  have dim : finrank ℝ (Fin («D».beforePulse+1) → ℝ) + finrank ℝ (Nrm k.1) < finrank ℝ (Old k.1) := by
    rw [Module.finrank_fin_fun,normal,old]
    have total := stressHeldCount pos
    have held := «D».heldCount
    omega
  obtain ⟨v,hv,unit⟩ := unit_in_held_kernel (Hold k).toLinearMap
    (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      radius B (materialRawDecode (n:=n) p) k).toLinearMap dim
    (stressMetricForm g k.1) (stressMetricForm_pos g k.1)
  let s := TotalSpace.mk' (SymmetricSquare Model) (E:=fun x : M => Old x) k.1 v
  let y : Moving radius B := ⟨(p,s,k.2),hv⟩
  exact ⟨y,unit,rfl,rfl⟩

local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg =>
  OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q sign y
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation "Marks" => PaidMark n M lo hi

section GaussianLifts
variable {b «D» raw z m ρ sf θ d ds ε δ C code g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {q p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {sign : ℝ}

private theorem OriginalGaussianNeighborhoodAt.mark_lift {y : Moving radius B}
    (stable : Stable ord radius B imm q sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace),
      (y.val.1,a)∈P.rawSource ∧ sprayMark ord (μ a)=(y.val.2.1.proj,y.val.2.2) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,w,_,hit,_⟩ := stable
  subst y
  exact ⟨μ,P,w.1.val.2,w.1.property,rfl⟩

/-- One sign and one successful center suffice for both conclusions.
The stress used to recover the mark lies over the chosen rotation p,
even when the local program uses a different reference parameter q. -/
theorem original_gaussian_held_and_compact_lift
    (success : ∀ y∈UnitAt radius B,y.val.1=p → Stable ord radius B imm q sign y)
    (k : Marks) :
    Surjective (Hold k) ∧
    ∃ (O : Set (Parameter×Marks)) (S : Set (Moving radius B)),
      IsOpen O ∧ (p,k)∈O ∧ IsCompact S ∧ S⊆UnitAt radius B ∧
        ∀ y∈UnitAt radius B,Foot y∈O → y∈S := by
  obtain ⟨y,unit,atP,atK⟩ := unit_moving_stress_above_mark b «D» raw z m ρ sf θ d ds ε δ C code
    g radius B imm p k
  obtain ⟨μ,P,a,ha,hit⟩ := OriginalGaussianNeighborhoodAt.mark_lift (success y unit atP)
  rw [atP] at ha
  rw [←hit.trans atK]
  exact ⟨P.held_onto_from_dimensions (b:=b) imm a
      (P.within_support (materialRawDecode (n:=n) p,a) ha),
    P.compact_moving_unit_window b g p a ha imm⟩

/-- Uniformity over nearby rotations follows from the actual successful
lifts of the central unit shell. The local atlas, its index type and the
test open sets need not arise from a regular rotation. -/
theorem finite_gaussian_window_of_unit_success
    (success : ∀ y∈UnitAt radius B,y.val.1=p → Stable ord radius B imm q sign y)
    {J : Type*} (V : J → Set (Moving radius B)) (opened : ∀ j,IsOpen (V j))
    (cover : ∀ y∈UnitAt radius B,y.val.1=p → ∃ j,y∈V j) :
    ∃ (s : Finset J) (r : ℝ),0<r ∧
      ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ j∈s,y∈V j :=
  finite_window_from_lifts (fun y : Moving radius B => y.val.1)
    (continuous_fst.comp continuous_subtype_val)
    (fun y : Moving radius B => ((y.val.2.1.proj,y.val.2.2) : Marks)) (UnitAt radius B) p
    (fun k => (original_gaussian_held_and_compact_lift success k).2) V opened cover

private theorem PaidGaussianRoom.held_at {order : ℕ} {O : Set (Moving radius B)} {κ price : ℝ}
    (room : PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign
      order O κ price) (y : Moving radius B) (hy : y∈O) :
    Surjective (Hold ((y.val.2.1.proj,y.val.2.2) : Marks)) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,kc,sub,core,jets,lift⟩ := room
  obtain ⟨w,_,hit⟩ := lift y hy
  subst y
  exact P.held_onto_from_dimensions (b:=b) imm w.1.val.2
    (P.within_support (materialRawDecode (n:=n) w.1.val.1,w.1.val.2) w.1.property)

/-- A later buyer can recover the held rank directly from an arbitrary
finite paid cover. A nonnegative radius is essential for this implication. -/
theorem FiniteGaussianRooms.held_onto_of_cover {order : ℕ} {r κ price : ℝ}
    (rooms : FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q p sign
      order r κ price) (hr : 0≤r) (k : Marks) :
    Surjective (Hold k) := by
  obtain ⟨y,unit,atP,atK⟩ := unit_moving_stress_above_mark b «D» raw z m ρ sf θ d ds ε δ C code
    g radius B imm p k
  obtain ⟨count,O,paid,cover⟩ := rooms
  obtain ⟨i,hy⟩ := cover y unit (by rw [atP]; exact Metric.mem_closedBall_self hr)
  obtain ⟨_,low,cost,_,_,room⟩ := paid i
  rw [←atK]
  exact PaidGaussianRoom.held_at room y hy

end GaussianLifts

#print axioms unit_moving_stress_above_mark
#print axioms original_gaussian_held_and_compact_lift
#print axioms finite_gaussian_window_of_unit_success
#print axioms FiniteGaussianRooms.held_onto_of_cover

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
