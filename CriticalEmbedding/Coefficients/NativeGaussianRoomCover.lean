import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeRegularGroupGeometry

/-! On each successful Gaussian chart, use one compact core for the Schur
maps, the original stress and dual norms, and every purchased derivative.
The resulting finite cover works throughout a ball around the given rotation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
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

private theorem gaussian_room_core {X Y Z W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace Z] [ProperSpace Z] [MetricSpace W]
    (markMap : X → Y) (strip : X → Z) (cs : Continuous strip) (x : X)
    (sectionAt : LocalMarkSectionAt markMap x) (y : Y) (hit : markMap x = y)
    (V : Set Z) (hV : V ∈ 𝓝 (strip x)) (R : Z → W) (cr : ContinuousAt R (strip x))
    (r : ℝ) (hr : 0 < r) :
    ∃ (O : Set Y) (K : Set Z), IsOpen O ∧ y ∈ O ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ w ∈ K, Metric.closedBall (R w) (r/2) ⊆ Metric.closedBall (R (strip x)) r) ∧
      ∀ t ∈ O, ∃ z, strip z ∈ K ∧ markMap z = t := by
  have good : V ∩ R ⁻¹' Metric.ball (R (strip x)) (r/2) ∈ 𝓝 (strip x) :=
    inter_mem hV (cr (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨d,hd,ball⟩ := Metric.mem_nhds_iff.mp good
  let K := Metric.closedBall (strip x) (d/2)
  have inside : K ⊆ V ∩ R ⁻¹' Metric.ball (R (strip x)) (r/2) :=
    (Metric.closedBall_subset_ball (half_lt_self hd)).trans ball
  have pre : strip ⁻¹' K ∈ 𝓝 x := cs.continuousAt (Metric.closedBall_mem_nhds _ (half_pos hd))
  have image := sectionAt.image_mem_nhds pre
  rw [hit] at image
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp image
  refine ⟨O,K,op,mem,isCompact_closedBall _ _,fun _ hw => (inside hw).1,?_,fun _ ht => sub ht⟩
  intro w hw u hu
  have h₁ : dist u (R w) ≤ r/2 := hu
  have h₂ : dist (R w) (R (strip x)) < r/2 := (inside hw).2
  exact (dist_triangle u (R w) (R (strip x))).trans
    ((add_le_add h₁ h₂.le).trans (add_halves r).le)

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

/-- Keep the same program, group and vector on a neighborhood of the marked stress. -/
theorem OriginalGaussianNeighborhoodAt.paid_room
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (y : Moving radius B) (stable : Stable width.le radius B imm q sign y) :
    ∃ (O : Set (Moving radius B)) (κ price : ℝ),IsOpen O ∧ y∈O ∧ 0<κ ∧ 0<price ∧
      Room width.le radius B imm q sign order O κ price := by
  classical
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w0,h0,hit,j,_,_,rank,ind,⟨V,opV,atV,inReg,schur⟩,_⟩ := stable
  let cmp := Cmp P q a ha imm
  let Z := ((Parameter×ChartSpace) × CubicKernelCoordinates cmp.ker)
  let strip (w : P.rawSource×CubicKernelCoordinates cmp.ker) : Z := (w.1.val,w.2)
  let c := strip w0
  let R (w : Z) := P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j
  let table := L.gaussianMatrices b P Names (NB imm μ) (TC μ) c j
  let X := columnsOfRealImag (table.1 0) (table.1 1)
  let A := columnsOfRealImag (table.2 0) (table.2 1)
  have eq : R c=physicalCubicTarget X A := by
    have hx : c.1 ∈ P.rawSource := w0.1.property
    change R c = pairStructuredReading table
    simp only [R,table,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hx]
  obtain ⟨v,r,hr,all⟩ := gaussianSuccessWindow_ball X A rank ind
  rw [←eq] at all
  have smooth := L.structured_smooth b P Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol gonto
  have cr : ContinuousAt R c :=
    (continuousOn_pi.mp smooth.continuousOn j).continuousAt (L.opened.mem_nhds h0)
  have cs : Continuous strip := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  obtain ⟨O,K,op,member,kc,inside,buffer,lift⟩ :=
    gaussian_room_core (P.movingStressMarkMap b q a ha imm) strip cs w0
      (P.moving_stress_mark_section b q a ha imm w0) y hit V (opV.mem_nhds atV) R cr r hr
  have ks : K⊆L.region := inside.trans inReg
  obtain ⟨a₀,ha₀,bounds⟩ := L.compact_original_group_norms g width spray hf hflag hsite hinner hsol K kc ks
  obtain ⟨price,hprice,paid⟩ := L.compact_gaussian_jets Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol
    gonto order K kc ks
  let κ := min a₀ (r/2)
  have hk : 0<κ := lt_min ha₀ (half_pos hr)
  refine ⟨O,κ,price,op,member,hk,hprice,μ,P,a,ha,onto,τ,plane,piv,dim,F,L,j,v,K,kc,ks,?_,paid,?_⟩
  · intro w hw
    obtain ⟨hx,floor,energy,sur,right,weak⟩ := bounds w hw
    obtain ⟨_,two⟩ := schur w (inside hw)
    have le : κ≤a₀ := min_le_left _ _
    refine ⟨hx,?_,two.1,two.2,L.floorAt_mono le floor,fun t ht => le.trans (energy t ht),
      sur,right,fun t ht => le.trans (weak t ht)⟩
    exact ((Metric.closedBall_subset_closedBall (min_le_right a₀ (r/2))).trans
      (buffer w hw)).trans all
  · exact lift

local notation:max "Atlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg low:arg high:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q p sign order r low high

/-- Pass from the actual local neighborhoods to one atlas around the chosen rotation. -/
theorem finite_gaussian_rooms_at_rotation
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q p : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation (lo := lo) (hi := hi) (f := f)
      b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ Atlas width.le radius B imm q p sign order r κ price := by
  apply finiteGaussianRooms_of_local b «D» raw z m ρ sf θ d ds ε δ C code g width radius B imm q p sign elected order
  intro y hy atP
  exact OriginalGaussianNeighborhoodAt.paid_room b «D» raw z m ρ sf θ d ds ε δ C code g
    width radius B spray imm q sign hf hflag hsite hinner hsol gonto order y (success y hy atP)

/-- Both signs use the same radius, positive floor and derivative price. -/
theorem finite_gaussian_rooms_both_signs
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
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Atlas width.le radius B imm q p sign order r κ price := by
  let chooseRoom := fun (sign : ℝ) (h : sign=1 ∨ sign= -1) =>
    finite_gaussian_rooms_at_rotation b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray imm q p sign
      hf hflag hsite hinner hsol gonto elected order (fun y hy atP => success y hy atP sign h)
  exact finiteGaussianRooms_of_two_signs b «D» raw z m ρ sf θ d ds ε δ C code g width radius B imm q p order chooseRoom

#print axioms OriginalGaussianNeighborhoodAt.paid_room
#print axioms finite_gaussian_rooms_at_rotation
#print axioms finite_gaussian_rooms_both_signs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
