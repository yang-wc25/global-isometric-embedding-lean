import CriticalEmbedding.Coefficients.NativeGaussianMarkClosures
import CriticalEmbedding.Coefficients.NativeGaussianFrameJets
import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeMovingGaussianPrices
import CriticalEmbedding.Coefficients.NativeRegularGroupGeometry

/-! On each successful Gaussian chart, use one compact core for the Schur
maps, the original stress and dual norms, and every purchased derivative.
The resulting finite cover works throughout a ball around the given rotation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 210000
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

local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

local notation:max "Room" ord:arg radius:arg B:arg imm:arg q:arg sign:arg order:arg O:arg κ:arg price:arg => PaidGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code
  g ord radius B imm q sign order O κ price
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

set_option backward.isDefEq.respectTransparency true
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- One actual chart and one compact numerical core for all derivative
orders and all lifts in the closed room. -/
def ClosedGaussianRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (O : Set (Moving radius B)) (κ : ℝ) (price : ℕ → ℝ) : Prop :=
  ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
    let s := SiteAt P q a
    let cmp := Cmp P q a ha imm
    ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot)
        (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (j : Fin (n/(17*96)))
        (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
        IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
          (∀ order,prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K (price order)) ∧
          ∀ y∈closure O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

local notation:max "ClosedRoom" ord:arg radius:arg B:arg imm:arg q:arg sign:arg O:arg low:arg prices:arg =>
  ClosedGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign O low prices

attribute [local irreducible] MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt

set_option linter.unusedSectionVars false

/-- Both zero extensions branch on the same source.  Work in the fixed
matrix spaces before inserting the moving geometric data. -/
private theorem selected_pair_window {I : Type*} [Fintype I]
    {active : Prop} [Decidable active]
    (entries : active → (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (hit : active) :
    let table := if h : active then entries h else 0
    let X := columnsOfRealImag (table.1 0) (table.1 1)
    let A := columnsOfRealImag (table.2 0) (table.2 1)
    9 ≤ ((phaseRowGram X A).map Complex.re).rank →
    (∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X A i v)) →
    ∃ v : Fin 96 → ℝ, ∃ r > 0,
      Metric.closedBall (if h : active then pairStructuredReading (entries h) else 0) r ⊆
        gaussianSuccessWindow v := by
  simp only [dif_pos hit]
  exact gaussianSuccessWindow_ball _ _

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.cotangentReindex materialPencilRead

/-- One open room, its closed lifts, the compact core, the group, the
success radius and the entire monotone sequence of prices are fixed before
the output order, normal frames and tangent bases are chosen. -/
theorem OriginalGaussianNeighborhoodAt.closed_paid_room_before_frames
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : Moving radius B) (stable : Stable width.le radius B imm q sign y) :
    ∃ (O : Set (Moving radius B)) (κ : ℝ) (price : ℕ → ℝ),
      IsOpen O ∧ y∈O ∧ IsCompact (closure O) ∧ 0<κ ∧ Monotone price ∧ (∀ k,0<price k) ∧
      ∃ (μ : ChartSpace → UnitMark) (P : Patch width.le radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
        let s := SiteAt P q a
        let cmp := Cmp P q a ha imm
        ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
          finrank ℝ plane=n/9 ∧
          ∃ (F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (Forms P s) cmp onto τ sign plane (Register P s) (originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot)
            (P.cubicBeta s) (P.cubicMask s) n) (prog : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (j : Fin (n/(17*96)))
            (v : Fin 96 → ℝ) (K : Set ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker)),
            IsCompact K ∧ K⊆prog.region ∧ prog.gaussianCoreReadings g j v K κ ∧
              (∀ {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
                (normal : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (μ x).1.1)
                (tangent : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)),
                ∀ order,prog.gaussianJetBounds labels normal tangent order K (price order)) ∧
              ∀ y∈closure O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
                P.movingStressMarkMap b q a ha imm w=y := by
  classical
  refine Exists.elim stable (fun μ location_1 => ?_)
  refine Exists.elim location_1 (fun P location_2 => ?_)
  refine Exists.elim location_2 (fun a location_3 => ?_)
  refine Exists.elim location_3 (fun ha location_4 => ?_)
  refine Exists.elim location_4 (fun onto location_5 => ?_)
  refine Exists.elim location_5 (fun τ location_6 => ?_)
  refine Exists.elim location_6 (fun plane location_7 => ?_)
  refine Exists.elim location_7 (fun piv location_8 => ?_)
  have dim := location_8.1
  refine Exists.elim location_8.2 (fun F location_10 => ?_)
  refine Exists.elim location_10 (fun L location_11 => ?_)
  refine Exists.elim location_11 (fun w0 location => ?_)
  have h0 := location.1
  have hit := location.2.1
  refine Exists.elim location.2.2 (fun j tests => ?_)
  have rank := tests.2.2.1
  have ind := tests.2.2.2.1
  refine Exists.elim tests.2.2.2.2.1 (fun V neighborhood => ?_)
  have opV := neighborhood.1
  have atV := neighborhood.2.1
  have inReg := neighborhood.2.2.1
  have schur := neighborhood.2.2.2
  let cmp := Cmp P q a ha imm
  let Z := ((Parameter×ChartSpace) × CubicKernelCoordinates cmp.ker)
  let strip (w : P.rawSource×CubicKernelCoordinates cmp.ker) : Z := (w.1.val,w.2)
  let c := strip w0
  let R (w : Z) := P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j
  have selected : ∃ v : Fin 96 → ℝ, ∃ r > 0,
      Metric.closedBall (R c) r ⊆ gaussianSuccessWindow v :=
    selected_pair_window (I:=Fin n) (active:=c.1∈P.rawSource)
      (fun h => P.movingGaussianMatrices b q a ha imm Names (NB imm μ) (TC μ)
        c.1.1 c.1.2 h (L.u j c) (L.right j c) (L.left j c))
      w0.1.property rank ind
  obtain ⟨v,r,hr,all⟩ := selected
  have smooth := L.structured_smooth b P Names (NB imm μ) (TC μ) width spray hf hflag hsite hinner hsol gonto
  have cr : ContinuousAt R c :=
    (continuousOn_pi.mp smooth.continuousOn j).continuousAt (L.opened.mem_nhds h0)
  letI : T2Space (TotalSpace (SymmetricSquare Model) (fun x : M => Old x)) :=
    gaussian_bundle_totalSpace_t2
  have source (w : Z) (hw : w∈V) : w.1∈P.rawSource :=
    (L.physical w (inReg hw)).choose
  obtain ⟨O,K,op,member,compact,kc,inside,buffer,allLifts⟩ :=
    gaussian_room_closed_core (P.movingStressMarkMap b q a ha imm)
      (P.movingStressMarkMap_continuous b q a ha imm) w0
      (P.moving_stress_mark_section b q a ha imm w0) y hit V (opV.mem_nhds atV) source R cr r hr
  have ks : K⊆L.region := inside.trans inReg
  obtain ⟨a₀,ha₀,bounds,price,increasing,hprice,paid⟩ :=
    L.compact_original_gaussian_bounds_all_orders (g:=g) Names (NB imm μ) (TC μ)
      width spray hf hflag hsite hinner hsol gonto K kc ks
  let κ := min a₀ (r/2)
  have hk : 0<κ := lt_min ha₀ (half_pos hr)
  refine ⟨O,κ,price,op,member,compact,hk,increasing,hprice,
    μ,P,a,ha,onto,τ,plane,piv,dim,F,L,j,v,K,kc,ks,?_,?_,allLifts⟩
  · intro w hw
    obtain ⟨hx,floor,energy,sur,right,weak⟩ := bounds w hw
    obtain ⟨_,two⟩ := schur w (inside hw)
    have le : κ≤a₀ := min_le_left _ _
    refine ⟨hx,?_,two.1,two.2,L.floorAt_mono (w:=w) (hx:=hx) le floor,fun t ht => le.trans (energy t ht),
      sur,right,fun t ht => le.trans (weak t ht)⟩
    exact ((Metric.closedBall_subset_closedBall (min_le_right a₀ (r/2))).trans
      (buffer w hw)).trans all
  · intro h r labels normal tangent order
    exact L.gaussianJetBounds_in_frames Names (NB imm μ) (TC μ) labels normal tangent
      width spray hf ks (paid order)

/-- The lift of the closure stays in a single compact core. The winning
group, vector, Schur maps, metric and physical weak floor are selected
before any derivative order is specified. -/
theorem OriginalGaussianNeighborhoodAt.closed_paid_room
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (y : Moving radius B) (stable : Stable width.le radius B imm q sign y) :
    ∃ (O : Set (Moving radius B)) (κ : ℝ) (price : ℕ → ℝ),
      IsOpen O ∧ y∈O ∧ IsCompact (closure O) ∧ 0<κ ∧ Monotone price ∧ (∀ k,0<price k) ∧
      ClosedRoom width.le radius B imm q sign O κ price := by
  have allFrames := OriginalGaussianNeighborhoodAt.closed_paid_room_before_frames
      b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray imm q sign
      hf hflag hsite hinner hsol gonto y stable
  refine Exists.elim allFrames (fun O outer_1 => ?_)
  refine Exists.elim outer_1 (fun κ outer_2 => ?_)
  refine Exists.elim outer_2 (fun price outer => ?_)
  refine Exists.elim outer.2.2.2.2.2.2 (fun μ coreData_4 => ?_)
  refine Exists.elim coreData_4 (fun P coreData_5 => ?_)
  refine Exists.elim coreData_5 (fun a coreData_6 => ?_)
  refine Exists.elim coreData_6 (fun ha coreData_7 => ?_)
  refine Exists.elim coreData_7 (fun onto coreData_8 => ?_)
  refine Exists.elim coreData_8 (fun τ coreData_9 => ?_)
  refine Exists.elim coreData_9 (fun plane coreData_10 => ?_)
  refine Exists.elim coreData_10 (fun piv coreData_11 => ?_)
  have dim := coreData_11.1
  refine Exists.elim coreData_11.2 (fun F coreData_13 => ?_)
  refine Exists.elim coreData_13 (fun L coreData_14 => ?_)
  refine Exists.elim coreData_14 (fun j coreData_15 => ?_)
  refine Exists.elim coreData_15 (fun v coreData_16 => ?_)
  refine Exists.elim coreData_16 (fun K coreData => ?_)
  exact ⟨O,κ,price,outer.1,outer.2.1,outer.2.2.1,outer.2.2.2.1,
    outer.2.2.2.2.1,outer.2.2.2.2.2.1,μ,P,a,ha,onto,τ,plane,piv,
    dim,F,L,j,v,K,coreData.1,coreData.2.1,coreData.2.2.1,
    coreData.2.2.2.1 Names (NB imm μ) (TC μ),coreData.2.2.2.2⟩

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
  obtain ⟨O,κ,price,op,member,_,hk,_,hp,room⟩ :=
    OriginalGaussianNeighborhoodAt.closed_paid_room b «D» raw z m ρ sf θ d ds ε δ C code g
      width radius B spray imm q sign hf hflag hsite hinner hsol gonto y stable
  refine Exists.elim room (fun μ fields_1 => ?_)
  refine Exists.elim fields_1 (fun P fields_2 => ?_)
  refine Exists.elim fields_2 (fun a fields_3 => ?_)
  refine Exists.elim fields_3 (fun ha fields_4 => ?_)
  refine Exists.elim fields_4 (fun onto fields_5 => ?_)
  refine Exists.elim fields_5 (fun τ fields_6 => ?_)
  refine Exists.elim fields_6 (fun plane fields_7 => ?_)
  refine Exists.elim fields_7 (fun piv fields_8 => ?_)
  have dim := fields_8.1
  refine Exists.elim fields_8.2 (fun F fields_10 => ?_)
  refine Exists.elim fields_10 (fun L fields_11 => ?_)
  refine Exists.elim fields_11 (fun j fields_12 => ?_)
  refine Exists.elim fields_12 (fun v fields_13 => ?_)
  refine Exists.elim fields_13 (fun K fields => ?_)
  exact ⟨O,κ,price order,op,member,hk,hp order,μ,P,a,ha,onto,τ,plane,piv,dim,F,L,j,v,K,
    fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1 order,
    fun t ht => fields.2.2.2.2 t (subset_closure ht)⟩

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

#print axioms gaussian_bundle_totalSpace_t2
#print axioms compact_mark_closure
#print axioms OriginalGaussianNeighborhoodAt.closed_paid_room_before_frames
#print axioms OriginalGaussianNeighborhoodAt.closed_paid_room
#print axioms OriginalGaussianNeighborhoodAt.paid_room
#print axioms finite_gaussian_rooms_at_rotation
#print axioms finite_gaussian_rooms_both_signs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
