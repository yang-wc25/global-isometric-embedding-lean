import CriticalEmbedding.Coefficients.NativeGaussianUniformRooms
import CriticalEmbedding.Coefficients.NativeAmbientReaderRooms
import CriticalEmbedding.Coefficients.NativePhysicalPolarReaderJets

/-! Physical covectors on the fixed compact cores of an elected signed
Gaussian cover. The same reader sequence prices point values and all orders
of the realized germs, without a differentiability assumption on frames. -/

noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
open CategoryTheory
open scoped Manifold
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

section GaussianPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "MarkAt" p:arg x:arg => (x,Prod.snd (P.rawRead (p,x)))
local notation "AtCompression" p:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b p (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx) imm
section Program
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a) ∈ P.rawSource}
  {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
variable {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)}
  {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
variable {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot
    (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
variable (prog : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)

local notation "Gamma" => Fin (n/(17*96))
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
variable {b P}

/-- The same order-zero bound applies to every terminal ordering and
normal basis. On the germ one may choose these independently at each
nearby point. Only the resulting physical covector is differentiated. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_reader_jets_on_group
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (j : Gamma) (K : Set Z) (compact : IsCompact K) (sub : K⊆prog.region) :
    ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧
      (∀ w ∈ K, prog.originalReaderBoundAt w j (price 0)) ∧
      ∀ w ∈ K, ∀ i : Fin 2,
      ∀ R : Z → (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ,
        (∀ᶠ y in 𝓝 w, prog.physicalPolarRead (j,i) y (R y)) →
        ContDiffAt ℝ ∞ R w ∧
        ∀ k, ∀ l ≤ k, ‖iteratedFDeriv ℝ l R w‖ ≤ price k := by
  obtain ⟨price,mono,pos,pay⟩ := prog.compact_physical_polar_reader_jets
    (completeOutputOrder «D».beforePulse (n-1))
    (fun x => originalGaussianBasis (f:=f) imm (μ x).1.1)
    href width spray hf hflag hsite hinner hsol gonto K compact sub
  refine ⟨price,mono,pos,?_,fun w hw i => (pay (j,i) w hw).2⟩
  intro w hw
  let hp := (prog.physical w (sub hw)).choose
  refine ⟨hp,?_⟩
  intro i t k later frame e J actual
  have original := (pay (j,i) w hw).1 actual ⟨hp,t,k,later,frame,fun _ => rfl⟩
  refine ⟨original.2,?_⟩
  intro R hR
  have other := (pay (j,i) w hw).1 R ⟨hp,t,k,later,frame,hR⟩
  exact ⟨other.1.trans original.1.symm,other.2⟩

end Program
end GaussianPatchProofs

section Readers
open scoped Matrix.Norms.Elementwise

variable (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
local notation "Arr" => FourColumnFamily n Amb
local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
local notation:max "Stable" ord:arg radius:arg B:arg imm:arg q:arg sign:arg y:arg => OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
  ord radius B imm q sign y

set_option backward.isDefEq.respectTransparency true
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation:max "ClosedRoom" ord:arg radius:arg B:arg imm:arg q:arg sign:arg O:arg low:arg prices:arg =>
  ClosedGaussianRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sign O low prices

/-- All derivatives belong to a single program. The group index, weak
stress, numerical compact set and lifts on the closure precede the order.
The pointwise reader bound is the zeroth entry in its jet price. -/
def ClosedGaussianReaderRoom (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q : Parameter) (sign : ℝ)
    (O : Set (Moving radius B)) (κ : ℝ) (price reader : ℕ → ℝ) : Prop :=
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
          (∀ w∈K,prog.originalReaderBoundAt w j (reader 0)) ∧
          (∀ w∈K,∀ i : Fin 2,
            ∀ R : ((Parameter×ChartSpace)×CubicKernelCoordinates cmp.ker) →
              (CriticalEmbedding.E («D».beforePulse+1) × Amb) →L[ℝ] ℝ,
              (∀ᶠ y in 𝓝 w, prog.physicalPolarRead (j,i) y (R y)) →
              ContDiffAt ℝ ∞ R w ∧
              ∀ k,∀ l ≤ k,‖iteratedFDeriv ℝ l R w‖ ≤ reader k) ∧
          ∀ y∈closure O,∃ w : P.rawSource × CubicKernelCoordinates cmp.ker,(w.1.val,w.2)∈K ∧
            P.movingStressMarkMap b q a ha imm w=y

local notation:max "NewRoom" ord:arg radius:arg B:arg imm:arg q:arg sg:arg O:arg low:arg costs:arg fees:arg =>
  ClosedGaussianReaderRoom b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q sg O low costs fees

/-- One finite cover with two sequences of costs, one for Gaussian
products and one for the physical polar readers. -/
def ClosedGaussianReaderRooms (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q p : Parameter) (sign : ℝ)
    (r κ : ℝ) (price reader : ℕ → ℝ) : Prop :=
  ∃ count : ℕ,∃ O : Fin count → Set (Moving radius B),
    (∀ i,IsOpen (O i) ∧ IsCompact (closure (O i)) ∧
      ∃ (low : ℝ) (cost fees : ℕ → ℝ),κ≤low ∧ (∀ k,cost k≤price k) ∧
        (∀ k,fees k≤reader k) ∧ NewRoom ord radius B imm q sign (O i) low cost fees) ∧
    ∀ y∈UnitAt radius B,y.val.1∈Metric.closedBall p r → ∃ i,y∈O i

local notation:max "NewAtlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sg:arg r:arg low:arg price:arg reader:arg =>
  ClosedGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q p sg r low price reader

local notation:max "ClosedAtlas" ord:arg radius:arg B:arg imm:arg q:arg p:arg sg:arg r:arg low:arg price:arg =>
  ClosedGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q p sg r low price

section Fixed
variable {«D» raw z m ρ sf θ d ds ε δ C code b g}
  {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)}
  {q p : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {sign r κ : ℝ} {price : ℕ → ℝ}

attribute [local irreducible] MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt MaterialKernelPatch.markTensorEquiv

theorem ClosedGaussianRoom.with_physical_reader_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    {O : Set (Moving radius B)} (room : ClosedRoom ord radius B imm q sign O κ price) :
    ∃ fee : ℕ → ℝ, Monotone fee ∧ (∀ k,0<fee k) ∧
      NewRoom ord radius B imm q sign O κ price fee := by
  refine Exists.elim room (fun μ fields_1 => ?_)
  refine Exists.elim fields_1 (fun P fields_2 => ?_)
  refine Exists.elim fields_2 (fun a fields_3 => ?_)
  refine Exists.elim fields_3 (fun ha fields_4 => ?_)
  refine Exists.elim fields_4 (fun onto fields_5 => ?_)
  refine Exists.elim fields_5 (fun τ fields_6 => ?_)
  refine Exists.elim fields_6 (fun plane fields_7 => ?_)
  refine Exists.elim fields_7 (fun pivot fields_8 => ?_)
  have dim := fields_8.1
  refine Exists.elim fields_8.2 (fun F fields_10 => ?_)
  refine Exists.elim fields_10 (fun L fields_11 => ?_)
  refine Exists.elim fields_11 (fun j fields_12 => ?_)
  refine Exists.elim fields_12 (fun v fields_13 => ?_)
  refine Exists.elim fields_13 (fun K fields => ?_)
  have compact := fields.1
  have sub := fields.2.1
  obtain ⟨fee,mono,positive,reader,germs⟩ :=
    L.compact_original_reader_jets_on_group
      href width spray hf hflag hsite hinner hsol gonto j K compact sub
  exact ⟨fee,mono,positive,μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,compact,sub,
    fields.2.2.1,fields.2.2.2.1,reader,germs,fields.2.2.2.2⟩

/-- Price every physical row at once on the elected cover. Increasing the
budget leaves all the core data and the closure lifts unchanged. -/
theorem ClosedGaussianRooms.with_physical_reader_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (menu : ClosedAtlas ord radius B imm q p sign r κ price) :
    ∃ fee : ℕ → ℝ, Monotone fee ∧ (∀ k,0<fee k) ∧
      ∀ budget : ℕ → ℝ,(∀ k,fee k≤budget k) →
        NewAtlas ord radius B imm q p sign r κ price budget := by
  classical
  obtain ⟨count,O,funded,covered⟩ := menu
  have pay (i : Fin count) :
      ∃ (low : ℝ) (cost fee : ℕ → ℝ),κ≤low ∧ (∀ k,cost k≤price k) ∧
        Monotone fee ∧ (∀ k,0<fee k) ∧
        NewRoom ord radius B imm q sign (O i) low cost fee := by
    obtain ⟨_,_,low,cost,floor,rate,room⟩ := funded i
    obtain ⟨fee,mon,pos,bought⟩ := ClosedGaussianRoom.with_physical_reader_jets
      href width spray hf hflag hsite hinner hsol gonto room
    exact ⟨low,cost,fee,floor,rate,mon,pos,bought⟩
  choose low cost fee floor rate mon pos bought using pay
  let total (k : ℕ) := 1 + ∑ i,fee i k
  have inc : Monotone total := fun _ _ hk =>
    add_le_add le_rfl (Finset.sum_le_sum (fun i _ => mon i hk))
  have positive (k : ℕ) : 0 < total k :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (pos i k).le)
  refine ⟨total,inc,positive,?_⟩
  intro budget le
  refine ⟨count,O,?_,covered⟩
  intro i
  refine ⟨(funded i).1,(funded i).2.1,low i,cost i,fee i,floor i,rate i,?_,bought i⟩
  intro k
  have bound : fee i k ≤ ∑ j,fee j k :=
    Finset.single_le_sum (f:=fun j => fee j k) (fun j _ => (pos j k).le) (Finset.mem_univ i)
  exact (bound.trans (le_add_of_nonneg_left zero_le_one)).trans (le k)

/-- The value bound in the one-order interface is independent of that order. -/
theorem ClosedGaussianReaderRooms.at_order {fee : ℕ → ℝ}
    (menu : NewAtlas ord radius B imm q p sign r κ price fee) (order : ℕ) :
    FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g
      ord radius B imm q p sign order r κ (price order) (fee 0) := by
  obtain ⟨count,O,funded,covered⟩ := menu
  refine ⟨count,O,?_,covered⟩
  intro i
  refine Exists.elim (funded i).2.2 (fun low chosen => ?_)
  refine Exists.elim chosen (fun cost paid => ?_)
  refine Exists.elim paid (fun reader facts => ?_)
  refine ⟨(funded i).1,low,cost order,reader 0,facts.1,facts.2.1 order,facts.2.2.1 0,?_⟩
  refine Exists.elim facts.2.2.2 (fun μ fields_1 => ?_)
  refine Exists.elim fields_1 (fun P fields_2 => ?_)
  refine Exists.elim fields_2 (fun a fields_3 => ?_)
  refine Exists.elim fields_3 (fun ha fields_4 => ?_)
  refine Exists.elim fields_4 (fun onto fields_5 => ?_)
  refine Exists.elim fields_5 (fun τ fields_6 => ?_)
  refine Exists.elim fields_6 (fun plane fields_7 => ?_)
  refine Exists.elim fields_7 (fun pivot fields_8 => ?_)
  have dim := fields_8.1
  refine Exists.elim fields_8.2 (fun F fields_10 => ?_)
  refine Exists.elim fields_10 (fun L fields_11 => ?_)
  refine Exists.elim fields_11 (fun j fields_12 => ?_)
  refine Exists.elim fields_12 (fun v fields_13 => ?_)
  refine Exists.elim fields_13 (fun K fields => ?_)
  exact ⟨μ,P,a,ha,onto,τ,plane,pivot,dim,F,L,j,v,K,fields.1,fields.2.1,fields.2.2.1,
    fields.2.2.2.1 order,fields.2.2.2.2.1,
    fun y hy => fields.2.2.2.2.2.2 y (subset_closure hy)⟩

end Fixed

/-- The two signs have one radius and spectral floor. Each observer may
realize the germ in different physical coordinates. All point values use
the fee at zero, even when a high order is requested. -/
theorem finite_signed_gaussian_reader_jets
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (width : lo<hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt (n := n) (pos := pos) (M := M) (Nmin := Nmin) (lo := lo) (hi := hi)
      «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (q p : Parameter)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (success : ∀ y∈UnitAt radius B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      Stable width.le radius B imm q sign y) :
    ∃ (r κ : ℝ) (price fee : ℕ → ℝ),0<r ∧ 0<κ ∧ (∀ k,0<price k) ∧
      Monotone fee ∧ (∀ k,0<fee k) ∧
      ∀ sg : ℝ,sg=1 ∨ sg= -1 →
        NewAtlas width.le radius B imm q p sg r κ price fee := by
  obtain ⟨r,κ,price,hr,hκ,hp,atlas⟩ := finite_gaussian_rooms_all_orders_of_unit_success
    b «D» raw z m ρ sf θ d ds ε δ C code g width radius B spray imm q p
    hf hflag hsite hinner hsol success
  have plus (y : Moving radius B) (unit : y∈UnitAt radius B) (atP : y.val.1=p) :=
    success y unit atP 1 (Or.inl rfl)
  have gonto (k : PaidMark n M lo hi) : Surjective (Hold k) :=
    (original_gaussian_held_and_compact_lift plus k).1
  have buy (sg : ℝ) (hs : sg=1 ∨ sg= -1) :=
    ClosedGaussianRooms.with_physical_reader_jets href width spray
      hf hflag hsite hinner hsol gonto (atlas sg hs)
  obtain ⟨p₁,m₁,h₁,read₁⟩ := buy 1 (Or.inl rfl)
  obtain ⟨p₂,m₂,_,read₂⟩ := buy (-1) (Or.inr rfl)
  let fee (k : ℕ) := max (p₁ k) (p₂ k)
  refine ⟨r,κ,price,fee,hr,hκ,hp,fun _ _ h => max_le_max (m₁ h) (m₂ h),
    fun k => (h₁ k).trans_le (le_max_left _ _),?_⟩
  intro sg hs
  rcases hs with rfl | rfl
  · exact read₁ fee (fun _ => le_max_left _ _)
  · exact read₂ fee (fun _ => le_max_right _ _)

end Readers

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_reader_jets_on_group
#print axioms ClosedGaussianReaderRoom
#print axioms ClosedGaussianReaderRooms
#print axioms ClosedGaussianRoom.with_physical_reader_jets
#print axioms ClosedGaussianRooms.with_physical_reader_jets
#print axioms ClosedGaussianReaderRooms.at_order
#print axioms finite_signed_gaussian_reader_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
