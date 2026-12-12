import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeMovingGaussianPrices

/-! Finite compact neighborhoods for the actual selected Gaussian groups, with lower and upper bounds on the same programs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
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

-- At almost every admissible center, each basic neighborhood meets the
-- first requirements in positive measure, so a later conull test still has a witness.
private theorem selectBufferedCenter {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [TopologicalSpace.SecondCountableTopology X]
    (ν : Measure X) {U : Set X} {keep early : X → Prop}
    (first : ∀ test : X → Prop,(∀ᵐ p ∂ν,test p) → ∃ p∈U,test p ∧ keep p)
    (he : ∀ᵐ p ∂ν,early p) :
    ∃ q∈U, keep q ∧ ∀ r : ℝ, 0<r → ∀ late : X → Prop,
      (∀ᵐ p ∂ν,p∈Metric.ball q r → late p) →
      ∃ p∈Metric.ball q r,(p∈U ∧ early p ∧ keep p) ∧ late p := by
  let E : Set X := {x | x∈U ∧ early x ∧ keep x}
  let J := ↥(TopologicalSpace.countableBasis X)
  letI : Countable J := (TopologicalSpace.countable_countableBasis X).to_subtype
  have each (j : J) : ∀ᵐ p ∂ν,p∈E → p∈j.val → ν (j.val ∩ E)≠0 := by
    by_cases hz : ν (j.val ∩ E)=0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p avoid
      exact fun ha hj => (avoid ⟨hj,ha⟩).elim
    · exact Filter.Eventually.of_forall fun _ _ _ => hz
  obtain ⟨q,hq,hgood,hkeep⟩ := first
    (fun p => early p ∧ ∀ j : J,p∈E → p∈j.val → ν (j.val ∩ E)≠0)
    (he.and (ae_all_iff.mpr each))
  have entered : q∈E := ⟨hq,hgood.1,hkeep⟩
  refine ⟨q,hq,hkeep,?_⟩
  intro r hr late hlate
  obtain ⟨U',basis,member,sub⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
    (show q ∈ Metric.ball q r from Metric.mem_ball_self hr) Metric.isOpen_ball
  by_contra empty
  apply hgood.2 ⟨U',basis⟩ entered member
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hlate] with p hp
  intro h
  exact empty ⟨p,sub h.1,h.2,hp (sub h.1)⟩

#print axioms selectBufferedCenter

private theorem compact_buffered_image {X Y Z T : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace Z] [ProperSpace Z] [MetricSpace T]
    (strip : X → Z) (cs : Continuous strip) («π» : X → Y) (x : X) (y : Y)
    (hit : «π» x=y) (hs : LocalMarkSectionAt «π» x)
    (R : Z → T) (cr : ContinuousAt R (strip x)) (V : Set Z) (opV : IsOpen V) (atV : strip x∈V)
    (target : Set T) (r : ℝ) (hr : 0<r) (all : Metric.closedBall (R (strip x)) r⊆target) :
    ∃ (K : Set Z) (O : Set Y),IsCompact K ∧ K⊆V ∧ IsOpen O ∧ y∈O ∧
      (∀ y'∈O,∃ w,strip w∈K ∧ «π» w=y') ∧ ∀ w∈K,Metric.closedBall (R w) (r/2)⊆target := by
  let c := strip x
  have nb : V∩R ⁻¹' Metric.ball (R c) (r/2) ∈𝓝 c :=
    Filter.inter_mem (opV.mem_nhds atV) (cr.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨a,ha,ball⟩ := Metric.mem_nhds_iff.mp nb
  let K := Metric.closedBall c (a/2)
  have inside : K⊆V∩R ⁻¹' Metric.ball (R c) (r/2) :=
    (Metric.closedBall_subset_ball (half_lt_self ha)).trans ball
  have pre : strip ⁻¹' K∈𝓝 x := cs.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos ha))
  have image := hs.image_mem_nhds pre
  rw [hit] at image
  obtain ⟨O,sub,op,member⟩ := mem_nhds_iff.mp image
  refine ⟨K,O,isCompact_closedBall _ _,fun _ hw => (inside hw).1,op,member,fun _ h => sub h,?_⟩
  intro w hw
  have hd : dist (R w) (R c)<r/2 := (inside hw).2
  intro u hu
  apply all
  change dist u (R c) ≤ r
  have hu' : dist u (R w) ≤ r/2 := hu
  exact (dist_triangle u (R w) (R c)).trans (by linarith only [hu',hd])

private theorem uniform_finite_rooms {J Y T : Type*} [TopologicalSpace Y] [MetricSpace T]
    (center : J → Y) (K : Set Y) (proj : Y → T) (p : T) (room : Set Y → ℝ → ℝ → Prop)
    (localRooms : ∀ i,∃ (O : Set Y) (κ price : ℝ),IsOpen O ∧ center i∈O ∧ 0<κ ∧ 0<price ∧ room O κ price)
    (select : ∀ O : J → Set Y,(∀ i,IsOpen (O i)) → (∀ i,center i∈O i) →
      ∃ (s : Finset J) (r : ℝ),0<r ∧ ∀ y∈K,proj y∈Metric.closedBall p r → ∃ i∈s,y∈O i) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ ∃ count : ℕ,∃ O : Fin count → Set Y,
      (∀ i,IsOpen (O i) ∧ ∃ low cap : ℝ,κ≤low ∧ cap≤price ∧ room (O i) low cap) ∧
      ∀ y∈K,proj y∈Metric.closedBall p r → ∃ i,y∈O i := by
  classical
  choose O low cap op member pos posCap roomData using localRooms
  obtain ⟨coverSet,r,hr,cover⟩ := select O op member
  obtain ⟨κ,hκ,uniform⟩ := finite_reading_floor (fun i : coverSet => low i.val) (fun i => pos i.val)
  let price := 1+∑ i : coverSet,cap i.val
  have hsum : 0≤∑ i : coverSet,cap i.val := Finset.sum_nonneg (fun i _ => (posCap i.val).le)
  have hprice : 0<price := by dsimp [price]; linarith only [hsum]
  let e := Fintype.equivFin coverSet
  refine ⟨r,κ,price,hr,hκ,hprice,Fintype.card coverSet,fun i => O (e.symm i).val,?_,?_⟩
  · intro i
    let j := e.symm i
    have upper : cap j.val≤∑ t : coverSet,cap t.val :=
      Finset.single_le_sum (f := fun t : coverSet => cap t.val) (fun t _ => (posCap t.val).le) (Finset.mem_univ j)
    exact ⟨op j.val,low j.val,cap j.val,uniform j,by dsimp [price]; linarith only [upper],roomData j.val⟩
  · intro y hy hp
    obtain ⟨i,mem,within⟩ := cover y hy hp
    refine ⟨e ⟨i,mem⟩,?_⟩
    rw [e.symm_apply_apply]
    exact within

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
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
end
attribute [local instance] oldNorm oldSpace oldFinite

set_option maxRecDepth 8192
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

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':arg => UniformEndpoint (n := n) (M := M)
  (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) (f := f)
  b «D» raw z sf ds seed m ρ θ d δ C ε'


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

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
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


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)


section Program
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))} {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ} {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation:max "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "At" w:arg => S P (w).1.1 (w).1.2
local notation:max "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left

variable {b} in
def MaterialKernelPatch.RawSignedProgram.gaussianCoreReadings (L : P.RawSignedProgram b q a ha imm F)
    (j : Groups) (v : Fin 96 → ℝ) (K : Set Z) (κ : ℝ) : Prop :=
  ∀ w∈K,∃ hx : w.1∈P.rawSource,
    let C' := CmpAt w hx
    let W' := Forms P (At w)
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
    let frame := fun i : Groups×Fin 96 => (nat (e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm (L.left i.1 w i.2)))).val
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
    Metric.closedBall (Target L w j) κ ⊆ gaussianSuccessWindow v ∧
      Surjective (intrinsicTerminalSchur W' (plane⊓(originalMaterialPivot pivot).read.ker) C' (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur W' (Register P (At w)) C' (L.u j w)) ∧ L.floorAt w hx κ ∧
      (∀ t : Groups×Fin 96 → ℝ,‖t‖=1 → κ≤stressMetricForm g (Mark w).1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
      ∃ (onto' : Surjective C') (right : ∀ j i,L.right j w i∈rightAt W' C' (L.u j w)),
        let weak := fun i : Groups×Fin 2 => P.physicalWeakReading b w.1.1 (At w) hs imm onto' (L.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ t : Groups×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖

end Program

def PaidGaussianRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price : ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := S P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K price ∧
          ∀ y∈O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

local notation:max "Room" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg => PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q sign order O κ price
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

theorem OriginalGaussianNeighborhoodAt.paid_room
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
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
    simp only [R,X,A,table,c,strip,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos w0.1.property,pairStructuredReading]
  obtain ⟨v,r,hr,all⟩ := gaussianSuccessWindow_ball X A rank ind
  rw [←eq] at all
  have smooth := L.structured_smooth b P Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol gonto
  have cr : ContinuousAt R c := ((continuous_apply j).continuousAt.comp (smooth.continuousOn.continuousAt (L.opened.mem_nhds h0)))
  have cs : Continuous strip := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  obtain ⟨K,O,kc,inside,op,member,lifts,buffer⟩ := compact_buffered_image strip cs
    (P.movingStressMarkMap b q a ha imm) w0 y hit (P.moving_stress_mark_section b q a ha imm w0)
    R cr V opV atV (gaussianSuccessWindow v) r hr all
  have ks : K⊆L.region := inside.trans inReg
  obtain ⟨a₀,ha₀,bounds⟩ := L.compact_original_group_norms g width spray hf hflag hsite hinner hsol K kc ks
  obtain ⟨price,hprice,paid⟩ := L.compact_gaussian_jets Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol
    gonto order K kc ks
  let κ := min a₀ (r/2)
  have hk : 0<κ := lt_min ha₀ (half_pos hr)
  refine ⟨O,κ,price,op,member,hk,hprice,μ,P,a,ha,onto,τ,plane,piv,dim,F,L,j,v,K,kc,ks,?_,paid,lifts⟩
  intro w hw
  obtain ⟨hx,floor,energy,sur,right,weak⟩ := bounds w hw
  obtain ⟨_,two⟩ := schur w (inside hw)
  have le : κ≤a₀ := min_le_left _ _
  exact ⟨hx,(Metric.closedBall_subset_closedBall (min_le_right a₀ (r/2))).trans (buffer w hw),
    two.1,two.2,L.floorAt_mono le floor,fun t ht => le.trans (energy t ht),
    sur,right,fun t ht => le.trans (weak t ht)⟩

/-- The finite rooms are fixed before moving the raw parameter away from the successful
rotation. The same lower bound, jet upper bound and group on each room serve every mark
in the smaller ball. The witnesses retain the compact numerical cores. -/
def FiniteGaussianRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (order : ℕ) (r κ price : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ ∃ low cap : ℝ,κ≤low ∧ cap≤price ∧ Room ord radius B imm q sign order (O i) low cap) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

local notation:max "Atlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sign:arg order:arg r:arg low:arg high:arg => FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q p sign order r low high

theorem finite_gaussian_rooms_at_rotation
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ Atlas width.le radius B imm q p sign order r κ price := by
  let J := {y : Moving radius B // y∈UnitAt radius B ∧ y.val.1=p}
  refine uniform_finite_rooms (fun i : J => i.val) (UnitAt radius B)
    (fun y : Moving radius B => y.val.1) p
    (PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code g width.le radius B imm q sign order) ?_ ?_
  · intro i
    exact OriginalGaussianNeighborhoodAt.paid_room b «D» raw z m ρ sf θ d ds ε δ C code g
      width radius B spray imm q sign hf hflag hsite hinner hsol gonto order i.val (success i.val i.property.1 i.property.2)
  · intro O op center
    exact movingUnitStressMarks_finite_window b «D» raw z m ρ sf θ d ds ε δ C code g
      width.le radius B imm p elected O op (fun y hy hp => ⟨⟨y,hy,hp⟩,center ⟨y,hy,hp⟩⟩)

theorem FiniteGaussianRooms.mono {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q p : Parameter} {sign : ℝ} {order : ℕ} {r r' κ κ' cap cap' : ℝ}
    (atlas : Atlas ord radius B imm q p sign order r κ cap) (hr : r'≤r) (hk : κ'≤κ) (hc : cap≤cap') :
    Atlas ord radius B imm q p sign order r' κ' cap' := by
  obtain ⟨count,O,props,covers⟩ := atlas
  refine ⟨count,O,?_,fun y hy hp => covers y hy (Metric.closedBall_subset_closedBall hr hp)⟩
  intro i
  obtain ⟨opened,low,high,le,ge,room⟩ := props i
  exact ⟨opened,low,high,hk.trans le,ge.trans hc,room⟩

theorem finite_gaussian_rooms_both_signs
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code width.le radius B imm p)
    (order : ℕ) (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Stable width.le radius B imm q sign y) :
    ∃ r κ price : ℝ,0<r ∧ 0<κ ∧ 0<price ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Atlas width.le radius B imm q p sign order r κ price := by
  let chooseRoom := fun sign (h : sign=1 ∨ sign= -1) =>
    finite_gaussian_rooms_at_rotation b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray imm q p sign
      hf hflag hsite hinner hsol gonto elected order (fun y hy atP => success y hy atP sign h)
  obtain ⟨r₁,κ₁,c₁,hr₁,hκ₁,hc₁,pos⟩ := chooseRoom 1 (Or.inl rfl)
  obtain ⟨r₂,κ₂,c₂,hr₂,hκ₂,hc₂,neg⟩ := chooseRoom (-1) (Or.inr rfl)
  refine ⟨min r₁ r₂,min κ₁ κ₂,max c₁ c₂,lt_min hr₁ hr₂,lt_min hκ₁ hκ₂,hc₁.trans_le (le_max_left _ _),?_⟩
  intro sign eitherSign
  rcases eitherSign with rfl | rfl
  · exact FiniteGaussianRooms.mono (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
      (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (g := g) pos (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)
  · exact FiniteGaussianRooms.mono (b := b) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
      (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (g := g) neg (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)

/-- Select the original endpoint and a persistent regular rotation before drawing the
final material parameter. All orders of the finite room budget then apply to the
two signs on every unit stress, with the same final rotation and the same endpoint. -/
theorem elect_original_buffered_gaussian_rooms
    (hn : max nativeComplexDirectionThreshold physicalSchurThreshold ≤ n)
    (width : lo < hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks,Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) width.le radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ p : Parameter,extra p) →
            ∀ R : Set Parameter, IsOpen R → 0∈R →
            ∃ q∈R, ∃ σ>0, ∃ p∈R, p∈Metric.ball q σ ∧ extra p ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
              OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm p ∧
              OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
              MaterialPairRegular z (f := f) width.le radius B p ∧
              (∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds e δ C code (f := f) (lo := lo) (hi := hi) g radius B,
                y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
                OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm q sign y) ∧
              ∀ order : ℕ, ∃ r κ price : ℝ, 0<r ∧ 0<κ ∧ 0<price ∧ ∀ sign : ℝ, sign=1 ∨ sign= -1 →
                FiniteGaussianRooms b «D» raw z m ρ sf θ d ds e δ C code g width.le radius B imm q p
                  sign order r κ price := by
  obtain ⟨slack,e,he,κ,E,hκ,geom,hs,held,fields⟩ :=
    elect_original_signed_regular_directions b «D» raw z m ρ sf θ d ds δ C code seed g hn width.le
      href imm hf hflag hsite hinner full numeric sw K O η installed upper hu
  refine ⟨slack,e,he,κ,E,hκ,geom,hs,held,?_⟩
  intro radius rad hr
  obtain ⟨V,B,op,slab,sm,norm,compare,spray,draw⟩ := fields radius rad hr
  refine ⟨V,B,op,slab,sm,norm,compare,spray,?_⟩
  intro extra ae R hR h₀
  obtain ⟨N,hN,atN,pairRegular⟩ :=
    materialPairRegular_near «D» raw z m ρ sf θ d ds e δ C code width.le radius B spray
  let keep := fun p : Parameter =>
    OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p ∧
    OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm p ∧
    OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e width.le radius B imm p
  have first (test : Parameter → Prop) (valid : ∀ᵐ p : Parameter,test p) :
      ∃ p∈R∩N,test p ∧ keep p := draw test valid (R∩N) (hR.inter hN) ⟨h₀,atN⟩
  obtain ⟨q,hq,kept,reselect⟩ := selectBufferedCenter volume first ae
  have large := (physicalSchurThreshold_spec ((le_max_right _ _).trans hn)).1
  obtain ⟨σ,hσ,event⟩ :=
    OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both b «D» raw z m ρ sf θ d ds
      e δ C code g (by omega) width radius B spray imm q (pairRegular q hq.2)
      hf hflag hsite hinner hs held kept.2.1
  let passed (p : Parameter) := ∀ y∈movingUnitStressMarks «D» raw z m ρ sf θ d ds e δ C code
    (f := f) (lo := lo) (hi := hi) g radius B, y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds e δ C code width.le radius B imm q sign y
  have late : ∀ᵐ p : Parameter, p∈Metric.ball q σ → passed p :=
    event.mono fun _ h hp => h (Metric.ball_subset_closedBall hp)
  obtain ⟨p,«near»,saved,success⟩ := reselect σ hσ passed late
  obtain ⟨hp,test,rotation,groups,complexCharts⟩ := saved
  refine ⟨q,hq.1,σ,hσ,p,hp.1,«near»,test,rotation,groups,complexCharts,pairRegular p hp.2,success,?_⟩
  intro order
  exact finite_gaussian_rooms_both_signs b «D» raw z m ρ sf θ d ds e δ C code g width radius B
    spray imm q p hf hflag hsite hinner hs held groups order success

#print axioms OriginalGaussianNeighborhoodAt.paid_room
#print axioms finite_gaussian_rooms_at_rotation
#print axioms FiniteGaussianRooms.mono
#print axioms finite_gaussian_rooms_both_signs
#print axioms elect_original_buffered_gaussian_rooms

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
