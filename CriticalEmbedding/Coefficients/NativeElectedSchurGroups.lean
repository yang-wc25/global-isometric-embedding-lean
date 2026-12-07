import CriticalEmbedding.Coefficients.NativeSimultaneousSchurCover
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

/-! # Signed material groups on the same elected field and rotation

Fix the finite moving atlas of the actual field before looking at any
raw parameter. Both the four-direction and the sixty-four-direction
measure estimates are imposed on its countable patches at once.
-/

noncomputable section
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
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z D.name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld D raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow D raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P => (Label → Nrm (μ P.center.2).1.1)
local notation "Point" P => (ChartSpace×Velocities P)
local notation "BaseOp" P => (P.compression P.center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (P.cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

/-- A signed family for all nonzero stresses on one original material
patch, with the actual physical reading order and signs. -/
def MaterialKernelPatch.signedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      signedCubicGroups W C₀ sur τ sign (univ∩(A:Set Cov)∩{x | (originalMaterialPivot j).read x=1})
        (P.cubicBeta s) (P.cubicMask s) n

/-- Keep the original sheet parameter and both Schur differentials of every group. -/
def MaterialKernelPatch.regularSignedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ sur τ sign A (Reg s) (originalMaterialPivot j)
        (P.cubicBeta s) (P.cubicMask s) n)

theorem MaterialKernelPatch.signed_groups_of_regular
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : Point P)
    (h : (q,s.1)∈P.rawSource) (groups : P.regularSignedGroupFiber b imm q s h) :
    P.signedGroupFiber b imm q s h := by
  obtain ⟨sur,all⟩ := groups
  refine ⟨sur,?_⟩
  intro τ hτ sign hs
  obtain ⟨A,j,dimA,⟨family⟩⟩ := all τ hτ sign hs
  exact ⟨A,j,dimA,family.to_signed⟩

end Patch

section Elected

local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "D₄" => (n-1-96*96)
local notation "RawDim" => finrank ℝ Raw
local notation "MC" => materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "OriginalSigns" => originalMaterialSigns D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε

/-- One finite material atlas and its countably many chart patches
cover every original mark for this rotation. On every admitted patch
all nonzero original compressed stresses receive both signed groups. -/
def OriginalSignedGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).signedGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

/-- The same marked covering condition, with the exact coordinates of
all finite groups on their common regular signed sheet. -/
def OriginalRegularSignedGroupRotation (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∃ (centers : Finset ((M×Angles)×M)) (U : (↥centers) → Set ChartSpace)
    (μ : (↥centers) → ChartSpace → UnitMark) (L : (↥centers) → Type) (_ : ∀ j,Countable (L j))
    (chart : ∀ j,L j → Patch ord radius B (μ j)),
    (∀ j,IsOpen (U j) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ j) (U j)) ∧
    (∀ k : PaidMark n M lo hi,∃ j : ↥centers,∃ x∈U j,∃ i : L j,sprayMark ord (μ j x)=k ∧
      (q,x)∈(chart j i).rawSource) ∧
    ∀ (j : ↥centers) (i : L j) (x : ChartSpace) (h : (q,x)∈(chart j i).rawSource),
      (chart j i).regularSignedGroupFiber b imm q (x,((chart j i).rawRead (q,x)).2) h

theorem OriginalRegularSignedGroupRotation.to_signed (ord : lo≤hi)
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (groups : OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    OriginalSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨centers,U,μ,L,count,P,charts,cover,atMark⟩ := groups
  refine ⟨centers,U,μ,L,count,P,charts,cover,?_⟩
  intro j i x hx
  exact (P j i).signed_groups_of_regular b imm q _ hx (atMark j i x hx)

/-- The chart witnesses are fixed before intersecting the two families
of conull events. Any actual selector may subsequently require this
event on its own raw parameter, using the displayed neighborhood. -/
theorem ae_original_regular_group_rotation_near (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (atlas : NativeMovingKernelAtlas D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) {κ κframe : ℝ} (hκ : 0<κ)
    (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos D.name raw numeric ρ sf θ sw K O d ds η) :
    ∃ V : Set Parameter,IsOpen V ∧ 0∈V ∧
      ∀ᵐ q : Parameter,q∈V → OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨a,ha,physical,centers,U,μ,chartSm,_,rep,charts⟩ := atlas
  choose L count P cover using charts
  letI (j : ↥centers) : Countable (L j) := count j
  let N := (j : ↥centers) × L j
  let I := N × Fin (finrank ℝ Cov)
  let pick : Fin 2 ↪ Fin 96 := Fin.castLEEmb (by decide)
  let bad := fun i : I => (P i.1.1 i.1.2).ambientFailures b (fun _ => originalMaterialPivot i.2) univ imm
  obtain ⟨tail,top,_⟩ := physicalSchurThreshold_spec large
  have charts₄ (i : I) : smoothImagesIn (bad i) univ (fun k => k<RawDim+4*D₄) :=
    (P i.1.1 i.1.2).all_original_frame_charts b g (by omega) imm hf hflag hsite hκ geom floor
      numeric sw K O η installed (fun _ => originalMaterialPivot i.2) pick
  have four := ae_direction_outside_union bad charts₄
  have high := ae_all_iff.mpr (fun i : N => (P i.1 i.2).ae_physical_high_schur_cover b g large imm geom hf hflag hsite)
  let decode := materialRawDecode (n := n)
  let V := decode ⁻¹' Metric.ball (0:Raw) a
  refine ⟨V,Metric.isOpen_ball.preimage decode.continuous,?_,?_⟩
  · simpa only [V,Set.mem_preimage,map_zero,Metric.mem_ball,dist_self] using ha
  · filter_upwards [four,high] with q avoid good
    intro hq
    refine ⟨centers,U,μ,L,count,P,chartSm,?_,?_⟩
    · intro k
      obtain ⟨j,x,hx,eq⟩ := rep k
      have has : (decode q,x)∈⋃ i,(P j i).source := by
        rw [(cover j).1]
        exact ⟨hq,hx⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp has
      exact ⟨j,x,hx,i,eq,hi⟩
    · intro j i x hx
      let p := P j i
      let s := (x,(p.rawRead (q,x)).2)
      let k := sprayMark ord (μ j x)
      have hs := p.within_support (decode q,x) hx
      have onto := (physical (decode q) hq k).2
      have reg : p.registerData b s := p.cubic_active_register b g (by omega) hf hκ geom floor numeric sw K O η installed s hs
      have eligible : p.schurEligible b q s := ⟨hx,rfl,onto,reg⟩
      have hi := good ⟨j,i⟩ s eligible
      have room : n-(pencilTestDim 96 n+1)+(pencilTestDim 96 n+1)≤n := by
        have := (signedHighNodeThreshold96_spec top).2
        omega
      apply p.original_material_regular_groups b g tail top imm geom signs q s hx rfl onto _ room hi
      intro T F t op ht sm fd
      obtain ⟨y,hy,allOut⟩ := avoid T F t op ht sm fd
      exact ⟨y,hy,fun l => allOut (⟨j,i⟩,l)⟩

theorem ae_original_signed_group_rotation_near (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (atlas : NativeMovingKernelAtlas D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) {κ κframe : ℝ} (hκ : 0<κ)
    (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos D.name raw numeric ρ sf θ sw K O d ds η) :
    ∃ V : Set Parameter,IsOpen V ∧ 0∈V ∧
      ∀ᵐ q : Parameter,q∈V → OriginalSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨V,op,zero,ae⟩ := ae_original_regular_group_rotation_near b D raw z m ρ sf θ d ds ε δ C code g
    ord radius B atlas large imm hf hflag hsite hκ geom floor signs numeric sw K O η installed
  refine ⟨V,op,zero,?_⟩
  filter_upwards [ae] with q hq
  intro hV
  exact OriginalRegularSignedGroupRotation.to_signed b D raw z m ρ sf θ d ds ε δ C code
    ord radius B imm q (hq hV)

local notation "Rads" radius ord => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (y.1,(sprayPulse lo hi ord y.2).val))
local notation "At" B radius ord => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (fun (i : Label) (y : UnitSlow) =>
    energyColumnOperator (B (y.1,(sprayPulse lo hi ord y.2).val) (ℓ i)))

/-- The zero member of an already elected sphere spray recovers the
rank and weak compression of its own base field at every closed mark. -/
theorem original_spray_base_rank_onto (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B) :
    (∀ y : M×Icc lo hi,allFourRankThree (B (y.1,y.2.val))) ∧
      ∀ k : PaidMark n M lo hi,Surjective (wk (B (k.1,k.2.2.val)) k) := by
  obtain ⟨normal,_,zero,_,a,ha,physical⟩ := spray
  have near : (0 : Raw)∈Metric.ball (0:Raw) a := by simpa using ha
  have ambient (v : UnitMark) (i : Label) :
      3≤finrank ℝ ((At B radius ord 0 v.1 i).toLinearMap.range) := by
    let L := ((At B radius ord 0 v.1 i).codRestrict (Nrm v.1.1) (normal 0 v.1 i)).toLinearMap
    have rankL : 3≤finrank ℝ L.range := (physical 0 near v).1 i
    change 3≤finrank ℝ ((Nrm v.1.1).subtype.comp L).range
    rwa [LinearMap.range_comp,Submodule.finrank_map_subtype_eq]
  constructor
  · rintro ⟨x,p⟩ i
    obtain ⟨t,rfl⟩ := sprayPulse_onto ord p
    let v : UnitMark := ((x,t),0)
    have rank := ambient v (ℓ.symm i)
    rw [zero] at rank
    simpa only [v,Equiv.apply_symm_apply] using rank
  · intro k
    obtain ⟨v,rfl⟩ := sprayMark_onto (M := M) (n := n) ord k
    have onto := (physical 0 near v).2.1
    have field : (fun i => columnCoordinates (At B radius ord 0 v.1 (ℓ.symm i)))=
        B (v.1.1,(sprayPulse lo hi ord v.1.2).val) := by
      funext i
      rw [zero]
      simp only [Equiv.apply_symm_apply,coordinates_operator]
    rw [field] at onto
    exact onto

/-- Use the actual sphere spray attached to the field selected by a
downstream mean or history theorem. The parameter is chosen once by
that theorem, after the countable patch conditions are available. -/
theorem elect_original_regular_groups_on_same_spray
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) (posR : ∀ i (y : M×Icc lo hi),0<radius i (y.1,y.2.val))
    (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol)
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos D.name raw numeric ρ sf θ sw K O d ds η)
    (retain : Parameter → Prop)
    (pick : ∀ extra : Parameter → Prop,(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter,IsOpen U →
      0∈U → ∃ q∈U,extra q ∧ retain q) (extra : Parameter → Prop) (ae : ∀ᵐ q : Parameter,extra q)
    (U : Set Parameter) (oU : IsOpen U) (zU : 0∈U) :
    ∃ q∈U,extra q ∧ retain q ∧ OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  have tail := (physicalSchurThreshold_spec large).1
  obtain ⟨rank,onto⟩ := original_spray_base_rank_onto D raw z m ρ sf θ d ds ε δ C code ord radius B spray
  have atlas := moving_atlas_of_elected_field D raw z m ρ sf θ d ds ε δ C code g ord (by omega) radius B V
    slab smooth normal rank onto posR rad href imm hf hflag hsite hinner hsol geom.1.1 hκ floor
  obtain ⟨N,hN,origin,high⟩ := ae_original_regular_group_rotation_near b D raw z m ρ sf θ d ds ε δ C code g
    ord radius B atlas large imm hf hflag hsite hκ geom floor signs numeric sw K O η installed
  let event := fun q : Parameter => extra q ∧ (q∈N →
    OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
  obtain ⟨q,hq,both,selected⟩ := pick event (ae.and high) (U∩N) (oU.inter hN) ⟨zU,origin⟩
  exact ⟨q,hq.1,both.1,selected,both.2 hq.2⟩

theorem elect_original_signed_groups_on_same_spray
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) (posR : ∀ i (y : M×Icc lo hi),0<radius i (y.1,y.2.val))
    (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sol)
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos D.name raw numeric ρ sf θ sw K O d ds η)
    (retain : Parameter → Prop)
    (pick : ∀ extra : Parameter → Prop,(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter,IsOpen U →
      0∈U → ∃ q∈U,extra q ∧ retain q) (extra : Parameter → Prop) (ae : ∀ᵐ q : Parameter,extra q)
    (U : Set Parameter) (oU : IsOpen U) (zU : 0∈U) :
    ∃ q∈U,extra q ∧ retain q ∧ OriginalSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨q,hq,hx,keep,groups⟩ := elect_original_regular_groups_on_same_spray b D raw z m ρ sf θ d ds ε δ C code g
    ord radius B V slab smooth normal rad posR spray large href imm hf hflag hsite hinner hsol hκ geom floor
    signs numeric sw K O η installed retain pick extra ae U oU zU
  exact ⟨q,hq,hx,keep,OriginalRegularSignedGroupRotation.to_signed b D raw z m ρ sf θ d ds ε δ C code
    ord radius B imm q groups⟩

end Elected

#print axioms original_spray_base_rank_onto
#print axioms elect_original_signed_groups_on_same_spray
#print axioms elect_original_regular_groups_on_same_spray

#print axioms ae_original_signed_group_rotation_near

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
