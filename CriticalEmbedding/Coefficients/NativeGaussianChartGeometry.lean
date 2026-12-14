import CriticalEmbedding.Coefficients.NativePreferredChartOverlap
import CriticalEmbedding.Coefficients.NativeMaterialPolarGeometry
import CriticalEmbedding.Coefficients.NativeGaussianReaderProgram
import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates

/-! The preferred tangent and stress coordinates on a compact Gaussian core.
The finite sums use the actual nonempty overlaps of the selected rooms,
with one joint bound for both signs on the original closed rotation ball. -/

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

local notation "SF₁" => SymmetricSquare Model
local notation:max "TrS" c:arg => trivializationAt SF₁ (fun x : M => Old x) c
local notation:max "TrV" c:arg => trivializationAt Model (TangentSpace IM) c

section GaussianPatches

open CriticalEmbedding.ThirdBatch06
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv materialPencilRead
local notation:max "S" patchData:arg p:arg a:arg =>
  (a,Prod.snd (MaterialKernelPatch.rawRead (P:=patchData) (p,a)))
local notation:max "Cmp" patchData:arg p:arg a:arg ha:arg imm:arg =>
  MaterialKernelPatch.cubicCompression (b:=b) (P:=patchData) p (S patchData p a)
    (MaterialKernelPatch.within_support patchData (materialRawDecode (n:=n) p,a) ha) imm
local notation:max "Register" patchData:arg s:arg =>
  Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta (P:=patchData) s))
local notation:max "Forms" patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=b) (P:=patchData) s)

/-- Pay a family of fixed prices with one number. The spare unit also
handles an empty set of chart centers or rooms. -/
private theorem finite_geometry_budget {ChartIndex₀ : Type*} [Fintype ChartIndex₀]
    (G : ChartIndex₀ → ℝ) (positive : ∀ i,0<G i) :
    ∃ threshold>(0:ℝ),∀ geometry≥threshold,∀ i,G i≤geometry := by
  have nonneg : 0≤∑ i,G i := Finset.sum_nonneg fun i _ => (positive i).le
  refine ⟨1+(∑ i,G i),add_pos_of_pos_of_nonneg zero_lt_one nonneg,?_⟩
  intro geometry ample i
  have le : G i≤∑ k,G k :=
    Finset.single_le_sum (f:=G) (fun k _ => (positive k).le) (Finset.mem_univ i)
  exact le.trans ((le_add_of_nonneg_left zero_le_one).trans ample)

private theorem extend_geometry_cover {RoomIndex Y : Type*} [Fintype RoomIndex] [TopologicalSpace Y]
    (O : RoomIndex → Set Y) (κ price bound : ℝ)
    (old : RoomIndex → ℝ → ℝ → ℝ → Prop) (newRoom : RoomIndex → ℝ → ℝ → ℝ → ℝ → Prop)
    (funded : ∀ i,IsOpen (O i) ∧ ∃ low high cost : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      old i low high cost)
    (purchase : ∀ i low high cost,old i low high cost → ∃ threshold>0,∀ geometry≥threshold,
      newRoom i low high cost geometry) :
    ∃ threshold>0,∀ geometry≥threshold,∀ i,IsOpen (O i) ∧
      ∃ low high cost : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧ newRoom i low high cost geometry := by
  classical
  have selected (i : RoomIndex) : ∃ low high cost G : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      0<G ∧ ∀ geometry≥G,newRoom i low high cost geometry := by
    obtain ⟨_,low,high,cost,hl,hh,hc,room⟩ := funded i
    obtain ⟨G,hG,pay⟩ := purchase i low high cost room
    exact ⟨low,high,cost,G,hl,hh,hc,hG,pay⟩
  choose low high cost G hl hh hc posG pay using selected
  obtain ⟨threshold,ht,large⟩ := finite_geometry_budget G posG
  exact ⟨threshold,ht,fun geometry ample i =>
    ⟨(funded i).1,low i,high i,cost i,hl i,hh i,hc i,pay i geometry (large geometry ample i)⟩⟩

section BufferedCore

-- The signed program and the cubic compression recur in the types of all
-- the chart witnesses, even when only the geometry bound changes.
set_option linter.unusedSectionVars false


variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
variable {imm : ∀ x : M,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)}

attribute [local instance] geometryFormAddGroup
variable {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm)}
variable {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
variable {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
variable {F : RegularSignedGroupFamily (X:=(CriticalEmbedding.E n →L[ℝ] ℝ)) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n:=n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot (X:=(CriticalEmbedding.E n →L[ℝ] ℝ)) pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (LinearMap.ker (Cmp P q a ha imm)))
local notation "Groups" => Fin (n/(17*96))
local notation:max "At" w:arg => S P (Prod.fst (Prod.fst w)) (Prod.snd (Prod.fst w))

variable {b}

private theorem MaterialKernelPatch.gaussian_anchor_tangent
    (point : Parameter×ChartSpace) (hs : point.2∈P.support) (A : Primitives) (η : Cov) :
    let x := (μ point.2).1.1
    let h := P.material_source point.2 hs
    let e := (chart_tangent_equiv h).choose
    let Q := (originalStressCoordinates (I := IM) b h).symm A
    e (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=
      ∑ i,materialPencilRead b A (b.coord i).toContinuousLinearMap η • b i := by
  intro x h e Q
  rw [←b.sum_repr (e (originalStressTangent x Q (η.comp e.toContinuousLinearMap)))]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t : ℝ => t • b i)
  change ((b.coord i).toContinuousLinearMap.comp e.toContinuousLinearMap)
    (originalStressTangent x Q (η.comp e.toContinuousLinearMap))=_
  rw [originalStressTangent_read]
  exact (P.gaussianPrimitivePolar b point.2 hs A (b.coord i).toContinuousLinearMap η).symm

/-- The geometry cost for this particular group in an actual preferred chart
of the material atlas. Empty overlaps require no lower bound on a point. -/
def MaterialKernelPatch.RawSignedProgram.chartGeometryOn
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ)
      (sign:=sign) (plane:=plane) (pivot:=originalMaterialPivot (X:=Cov) pivot) F) (j : Groups) (K : Set Z)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (D₀ : Set M)
    (inChart : D₀⊆(extChartAt IM c).source) (price : ℝ) : Prop :=
  ∀ w∈K,∀ base : (μ w.1.2).1.1∈D₀,∀ hp : w.1∈P.rawSource,
    let hs := P.within_support (materialRawDecode (n:=n) w.1.1,w.1.2) hp
    let cot := P.cotangentReindex (At w) hs
    let mark := μ w.1.2
    let source := inChart base
    let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (L.left j w k)
    (∑ ν : Fin 2,∑ i : Fin 96,‖(chart_tangent_equiv source).choose
      (originalStressTangent mark.1.1 (Y i) (cot (L.right j w ν)))‖) *
      (∑ k : Fin 96,‖originalChartTensorEquiv tensor source (Y k)‖) ≤ price

/-- Before any rotation widths are chosen, price the chart coordinates of
all actual left tensors and both right contractions on the overlap of the
elected compact core with a compact material chart core. The latter uses
its own preferred tangent and stress trivializations. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ)
      (sign:=sign) (plane:=plane) (pivot:=originalMaterialPivot (X:=Cov) pivot) F) (j : Groups)
    (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (tensor : H ≃ₗ[ℝ] SymmetricSquare Model) (c : M)
    (D₀ : Set M) (compactD : IsCompact D₀) (inChart : D₀⊆(extChartAt IM c).source) :
    ∃ price>0,L.chartGeometryOn j K tensor c D₀ inChart price := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let foot (w : K) := (μ w.val.1.2).1.1
  have supp (w : K) : w.val.1.2∈P.support :=
    P.within_support _ (L.physical w.val (sub w.property)).choose
  have cf : Continuous foot := ((P.mark_smooth.continuousOn.comp_continuous
    (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) supp).fst).fst
  let U (i : Fin 96) (w : Z) := P.gaussianLeftPrimitive b q a ha imm w.1 (L.left j w i)
  have cu (i : Fin 96) : Continuous fun w : K => U i w.val := by
    have gU : ContinuousOn (U i) K := by
      intro w hw
      have smooth := P.gaussianLeftPrimitive_smoothAt b q a ha imm Prod.fst (fun v => L.left j v i)
        w (L.physical w (sub hw)).choose contDiffAt_fst (((L.smooth j).2.2 i).contDiffAt (L.opened.mem_nhds (sub hw)))
      exact smooth.continuousAt.continuousWithinAt
    exact gU.domRestrict
  let R (ν : Fin 2) (w : K) := L.right j w.val ν
  have cr (ν : Fin 2) : Continuous (R ν) :=
    ((L.smooth j).2.1 ν).continuousOn.comp_continuous continuous_subtype_val (fun w => sub w.property)
  obtain ⟨G,hG,paid⟩ := compact_material_polar_geometry b P.anchor c foot cf
    (fun w => P.material_source _ (supp w)) D₀ compactD inChart tensor
    (fun i (w : K) => U i w.val) cu R cr
  refine ⟨G,hG,?_⟩
  intro w hw base hp hs cot mark source Y
  exact paid ⟨w,hw⟩ base Y
    (fun i => P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (L.left j w i))

/-- Fix the geometry of the actual core over every preferred chart
before attaching a price to the room and its reader. -/
private theorem MaterialKernelPatch.RawSignedProgram.compact_terminal_charts
    (L : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ)
      (sign:=sign) (plane:=plane) (pivot:=originalMaterialPivot (X:=Cov) pivot) F) (j : Groups)
    (K : Set Z) (compact : IsCompact K) (sub : K⊆L.region)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {J : Type*} [Fintype J] (tensor : H ≃ₗ[ℝ] SymmetricSquare Model)
    (center : J → M) (core₀ : J → Set M) (inChart : ∀ i,core₀ i⊆(extChartAt IM (center i)).source)
    (closedCore : ∀ i,IsCompact (core₀ i)) :
    ∃ threshold>0,∀ geometry≥threshold,∀ i,
      L.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) geometry := by
  have fees (i : J) :=
    MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
      (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (lo:=lo) (hi:=hi) (f:=f) (ord:=ord) (radius:=radius) (B:=B) (μ:=μ) (P:=P)
      (q:=q) (a:=a) (ha:=ha) (imm:=imm) (onto:=onto) (τ:=τ)
      (plane:=plane) (pivot:=pivot) (sign:=sign) (F:=F)
      L j K compact sub tensor (center i) (core₀ i) (closedCore i) (inChart i)
  let G (i : J) := (fees i).choose
  have chosen := finite_geometry_budget G (fun i => (fees i).choose_spec.1)
  refine ⟨chosen.choose,chosen.choose_spec.1,?_⟩
  intro geometry ample i w hw base hp
  exact ((fees i).choose_spec.2 w hw base hp).trans (chosen.choose_spec.2 geometry ample i)

end BufferedCore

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

def PaidGaussianChartRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x : M,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (sign : ℝ)
    (order : ℕ) (O : Set (Moving radius B)) (κ price bound geometry : ℝ) : Prop :=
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
          prog.gaussianJetBounds Names (NB imm μ) (TC μ) order K price ∧
          (∀ w∈K,prog.originalReaderBoundAt w j bound) ∧
          (∀ i : J,prog.chartGeometryOn j K tensor (center i) (core₀ i) (inChart i) geometry) ∧
          ∀ y∈O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

def FiniteGaussianChartRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x : M,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (order : ℕ) (r κ price bound geometry : ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ ∃ low high cost : ℝ,κ≤low ∧ high≤price ∧ cost≤bound ∧
      PaidGaussianChartRoom
        b «D» raw z m ρ sf θ d ds ε δ C code g tensor center core₀ inChart
        ord radius B imm q sign order (O i) low high cost geometry) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

variable {b «D» raw z m ρ sf θ d ds ε δ C code g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x : M,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {q p : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {order : ℕ}
  {r κ price bound sign : ℝ}

local notation:max "OldAtlas" sg:arg => FiniteGaussianReaderRooms
  b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q p sg order r κ price bound
local notation:max "OldRoom" sg:arg O:arg low:arg high:arg cap:arg => PaidGaussianReaderRoom
  b «D» raw z m ρ sf θ d ds ε δ C code g
  ord radius B imm q sg order O low high cap
local notation:max "ChartRoom" sg:arg O:arg low:arg high:arg cap:arg geom:arg => PaidGaussianChartRoom
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q sg order O low high cap geom
local notation:max "ChartMenus" sg:arg geom:arg => FiniteGaussianChartRooms
  b «D» raw z m ρ sf θ d ds ε δ C code g
  tensor center core₀ inChart ord radius B imm q p sg order r κ price bound geom

theorem PaidGaussianReaderRoom.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) {O : Set (Moving radius B)} {low high cap : ℝ}
    (room : OldRoom sign O low high cap) :
    ∃ threshold>0,∀ geometry≥threshold,ChartRoom sign O low high cap geometry := by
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
  have jets := fields.2.2.2.1
  have reader := fields.2.2.2.2.1
  have hit := fields.2.2.2.2.2
  have purchase := MaterialKernelPatch.RawSignedProgram.compact_terminal_charts
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (lo:=lo) (hi:=hi) (f:=f) (ord:=ord) (radius:=radius) (B:=B) (μ:=μ) (P:=P)
    (q:=q) (a:=a) (ha:=ha) (imm:=imm) (onto:=onto) (τ:=τ)
    (plane:=plane) (pivot:=pivot) (sign:=sign) (F:=F)
    L j K compact sub tensor center core₀ inChart closedCore
  refine ⟨purchase.choose,purchase.choose_spec.1,?_⟩
  intro geometry ample
  exact ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,core,jets,reader,
    purchase.choose_spec.2 geometry ample,hit⟩

/-- The geometry menu has the same rooms, nominations, floors, raw center,
and preselected reader price. The sum also covers an empty site family. -/
theorem FiniteGaussianReaderRooms.with_chart_geometry
    (closedCore : ∀ i,IsCompact (core₀ i)) (menu : OldAtlas sign) :
    ∃ threshold>0,∀ geometry≥threshold,ChartMenus sign geometry := by
  let count := menu.choose
  let O : Fin count → Set (Moving radius B) := menu.choose_spec.choose
  have funded := menu.choose_spec.choose_spec.1
  have cover := menu.choose_spec.choose_spec.2
  have buy := extend_geometry_cover O κ price bound
    (fun i low high fee => OldRoom sign (O i) low high fee)
    (fun i low high fee G => ChartRoom sign (O i) low high fee G) funded
    (fun i low high fee room =>
      PaidGaussianReaderRoom.with_chart_geometry tensor center core₀ inChart closedCore room)
  exact ⟨buy.choose,buy.choose_spec.1,fun geometry ample =>
    ⟨count,O,buy.choose_spec.2 geometry ample,cover⟩⟩

/-- Both signs share this geometry budget before choosing either physical
scale or the subsequent polar frame. -/
theorem finite_signed_chart_geometry (closedCore : ∀ i,IsCompact (core₀ i))
    (menus : ∀ sg : ℝ,sg=1 ∨ sg= -1 → OldAtlas sg) :
    ∃ geometry>0,∀ sg : ℝ,sg=1 ∨ sg= -1 → ChartMenus sg geometry := by
  obtain ⟨plus,hp,plusRoom⟩ :=
    (menus 1 (Or.inl rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  obtain ⟨minus,_,minusRoom⟩ :=
    (menus (-1) (Or.inr rfl)).with_chart_geometry tensor center core₀ inChart closedCore
  refine ⟨max plus minus,hp.trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact plusRoom _ (le_max_left _ _)
  · exact minusRoom _ (le_max_right _ _)

end JointFiniteRooms
end GaussianPatches

#print axioms spectral_stress_base
#print axioms MaterialKernelPatch.RawSignedProgram.compact_terminal_geometry
#print axioms PaidGaussianReaderRoom.with_chart_geometry
#print axioms FiniteGaussianReaderRooms.with_chart_geometry
#print axioms finite_signed_chart_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
