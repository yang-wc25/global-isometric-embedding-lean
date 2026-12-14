import CriticalEmbedding.Coefficients.NativeGaussianRoomCover

/-! The compact cores selected at order zero lift the closure of every
open room. They give the full parameter and stress derivatives at every
order, with the radius, lower bound, groups and lifts fixed in advance. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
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
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance windowSubspaceFree {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : Submodule ℝ X) : Module.Free ℝ U :=
  Module.Free.of_divisionRing ℝ U

private local instance windowLinearSpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := Y)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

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

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

local notation:max "Room" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg => PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q sign order O κ price
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

set_option backward.isDefEq.respectTransparency true
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation:max "Atlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg low:arg high:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q p sign order r low high

local notation:max "ClosedRoom" ord:arg radius:arg B:arg imm:arg q:arg sign:arg O:arg low:arg prices:arg =>
  ClosedGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign O low prices

/-- The finite atlas and all its programs precede every order request. -/
def ClosedGaussianRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (r κ : ℝ) (price : ℕ → ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ IsCompact (closure (O i)) ∧
      ∃ (low : ℝ) (cost : ℕ → ℝ),κ≤low ∧ (∀ k,cost k≤price k) ∧
        ClosedRoom ord radius B imm q sign (O i) low cost) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

local notation:max "ClosedAtlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg r:arg low:arg prices:arg =>
  ClosedGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q p sign r low prices

section Reprice

variable {«D» raw z m ρ sf θ d ds ε δ C code b g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
  {q p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {sign r κ cap : ℝ}

theorem PaidGaussianRoom.closed_all_orders
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {O : Set (Moving radius B)} (room : Room ord radius B imm q sign 0 O κ cap) :
    IsCompact (closure O) ∧ ∃ price : ℕ → ℝ,(∀ k,0<price k) ∧
      ClosedRoom ord radius B imm q sign O κ price := by
  classical
  obtain ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,kc,sub,core,_,lift⟩ := room
  letI : T2Space (TotalSpace (SymmetricSquare Model) (fun x : M => Old x)) :=
    gaussian_bundle_totalSpace_t2
  obtain ⟨compact,all⟩ := compact_mark_closure (P.movingStressMarkMap b q a ha imm)
    (P.movingStressMarkMap_continuous b q a ha imm) K kc
    (fun w hw => (core w hw).choose) O lift
  obtain ⟨price,_,positive,jets⟩ :=
    L.compact_gaussian_jet_prices Names (NB imm μ) (TC μ) width spray
      hf hflag hsite hinner hsol gonto K kc sub
  exact ⟨compact,price,positive,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,kc,sub,core,jets,all⟩

theorem FiniteGaussianRooms.closed_all_orders
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (rooms : Atlas ord radius B imm q p sign 0 r κ cap) :
    ∃ price : ℕ → ℝ,(∀ k,0<price k) ∧
      ∀ budget : ℕ → ℝ,(∀ k,price k≤budget k) → ClosedAtlas ord radius B imm q p sign r κ budget := by
  classical
  obtain ⟨count,O,paid,cover⟩ := rooms
  have buy (i : Fin count) :
      ∃ (low : ℝ) (cost : ℕ → ℝ),κ≤low ∧ (∀ k,0<cost k) ∧ IsCompact (closure (O i)) ∧
        ClosedRoom ord radius B imm q sign (O i) low cost := by
    obtain ⟨_,low,_,hl,_,room⟩ := paid i
    obtain ⟨compact,cost,pos,data⟩ := PaidGaussianRoom.closed_all_orders width spray
      hf hflag hsite hinner hsol gonto room
    exact ⟨low,cost,hl,pos,compact,data⟩
  choose low cost hl pos compact data using buy
  let price := fun k => 1 + ∑ i,cost i k
  have positive (k : ℕ) : 0<price k :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (pos i k).le)
  refine ⟨price,positive,?_⟩
  intro budget upper
  refine ⟨count,O,?_,cover⟩
  intro i
  refine ⟨(paid i).1,compact i,low i,cost i,hl i,?_,data i⟩
  intro k
  have bound : cost i k ≤ ∑ j,cost j k :=
    Finset.single_le_sum (f:=fun j => cost j k) (fun j _ => (pos j k).le) (Finset.mem_univ i)
  exact (bound.trans (le_add_of_nonneg_left zero_le_one)).trans (upper k)

theorem ClosedGaussianRooms.at_order {budget : ℕ → ℝ}
    (rooms : ClosedAtlas ord radius B imm q p sign r κ budget) (k : ℕ) :
    Atlas ord radius B imm q p sign k r κ (budget k) := by
  obtain ⟨count,O,paid,cover⟩ := rooms
  refine ⟨count,O,?_,cover⟩
  intro i
  obtain ⟨opened,_,low,cost,hl,bound,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,kc,sub,core,jets,lift⟩ := paid i
  exact ⟨opened,low,cost k,hl,bound k,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,kc,sub,core,
    jets k,fun y hy => lift y (subset_closure hy)⟩

end Reprice

/-- Both signs share the radius, the spectral lower bound and the
sequence of prices. Even the numerical cores and the lifts of all
boundary marks are fixed before the derivative order is requested. -/
theorem finite_gaussian_rooms_all_orders
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q p : Parameter)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation (lo := lo) (hi := hi) (f := f)
      b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Stable width.le radius B imm q sign y) :
    ∃ (r κ : ℝ) (price : ℕ → ℝ),0<r ∧ 0<κ ∧ (∀ k,0<price k) ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ClosedAtlas width.le radius B imm q p sign r κ price := by
  obtain ⟨r,κ,_,hr,hκ,_,rooms⟩ :=
    finite_gaussian_rooms_both_signs b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray
      imm q p hf hflag hsite hinner hsol gonto elected 0 success
  obtain ⟨positive,hpos,keepPositive⟩ := FiniteGaussianRooms.closed_all_orders width spray
    hf hflag hsite hinner hsol gonto (rooms 1 (Or.inl rfl))
  obtain ⟨negative,_,keepNegative⟩ := FiniteGaussianRooms.closed_all_orders width spray
    hf hflag hsite hinner hsol gonto (rooms (-1) (Or.inr rfl))
  let price := fun k => max (positive k) (negative k)
  refine ⟨r,κ,price,hr,hκ,fun k => (hpos k).trans_le (le_max_left _ _),?_⟩
  intro sign hs
  rcases hs with rfl | rfl
  · exact keepPositive price (fun _ => le_max_left _ _)
  · exact keepNegative price (fun _ => le_max_right _ _)

#print axioms PaidGaussianRoom.closed_all_orders
#print axioms FiniteGaussianRooms.closed_all_orders
#print axioms ClosedGaussianRooms.at_order
#print axioms finite_gaussian_rooms_all_orders

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
