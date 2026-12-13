import CriticalEmbedding.Coefficients.NativeMaterialSignedGroups
import CriticalEmbedding.Coefficients.NativeSimultaneousSchurCover
import CriticalEmbedding.Coefficients.NativeOriginalFourDirectionSelection

/-! # Signed material groups on the same elected field and rotation

Fix the finite moving atlas of the actual field before looking at any
raw parameter. Both the four-direction and the sixty-four-direction
measure estimates are imposed on its countable patches at once.
-/

noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section ElectedParameters

private theorem elected_rank_of_restriction {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : U →L[ℝ] V) (W : Submodule ℝ V) (mem : ∀ x, A x ∈ W)
    (rank : 3 ≤ finrank ℝ (A.codRestrict W mem).toLinearMap.range) :
    3 ≤ finrank ℝ A.toLinearMap.range := by
  let L := (A.codRestrict W mem).toLinearMap
  change 3 ≤ finrank ℝ (W.subtype.comp L).range
  rwa [LinearMap.range_comp, Submodule.finrank_map_subtype_eq]

private theorem elected_pick_intersection {X : Type*} [TopologicalSpace X] [Zero X]
    {F : Filter X} {retain extra regular : X → Prop}
    (pick : ∀ test : X → Prop, (∀ᶠ q in F, test q) → ∀ U : Set X, IsOpen U →
      0 ∈ U → ∃ q ∈ U, test q ∧ retain q)
    (ae : ∀ᶠ q in F, extra q) (U : Set X) (opened : IsOpen U) (zero : 0 ∈ U)
    (N : Set X) (op : IsOpen N) (origin : 0 ∈ N)
    (high : ∀ᶠ q in F, q ∈ N → regular q) :
    ∃ q ∈ U, extra q ∧ retain q ∧ regular q := by
  obtain ⟨q,hq,both,selected⟩ := pick (fun q => extra q ∧ (q ∈ N → regular q))
    (ae.and high) (U ∩ N) (opened.inter op) ⟨zero,origin⟩
  exact ⟨q,hq.1,both.1,selected,both.2 hq.2⟩

private theorem elected_common_bounds {u a b c e : ℝ}
    (he : e ∈ Ioo 0 (min u (min a (min b c)))) :
    e ∈ Ioo 0 u ∧ |e| ≤ a ∧ e ∈ Ioc 0 b ∧ |e| ≤ c ∧ e ∈ Ioc 0 c := by
  have h := he.2.le.trans (min_le_right _ _)
  have tail := h.trans (min_le_right _ _)
  rw [abs_of_pos he.1]
  exact ⟨⟨he.1, he.2.trans_le (min_le_left _ _)⟩, h.trans (min_le_left _ _),
    ⟨he.1, tail.trans (min_le_left _ _)⟩, tail.trans (min_le_right _ _),
    he.1, tail.trans (min_le_right _ _)⟩

private theorem elected_retain_rotation {X : Type*} {U : Set X}
    {test rotation details : X → Prop}
    (draw : ∃ q ∈ U, test q ∧ rotation q ∧ details q) :
    ∃ q ∈ U, test q ∧ rotation q := by
  obtain ⟨q,hq,pass,rot,_⟩ := draw
  exact ⟨q,hq,pass,rot⟩

variable {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
  (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance electedAbstractForms : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem elected_regular_marks (C : W →ₗ[ℝ] E) (A : Submodule ℝ X)
    (β : J → X) (mask : J → ℝ) {n : ℕ} (large : 17*96 ≤ n)
    (groups : ∃ sur : Surjective C, ∀ τ : C.ker, τ ≠ 0 → ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ∃ (plane : Submodule ℝ X) (i : Fin (finrank ℝ X)), finrank ℝ plane = n/9 ∧
        Nonempty (RegularSignedGroupFamily W C sur τ sign plane A (originalMaterialPivot (X := X) i) β mask n)) :
    ∃ sur : Surjective C, ∀ τ : C.ker, τ ≠ 0 → ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
      ∃ (plane : Submodule ℝ X) (i : Fin (finrank ℝ X)), finrank ℝ plane = n/9 ∧
      ∃ family : RegularSignedGroupFamily W C sur τ sign plane A (originalMaterialPivot (X := X) i) β mask n,
      ∃ j : Fin (n/(17*96)),
        let u := (family.mark j).u
        (originalMaterialPivot (X := X) i).read u = 1 ∧ 0 < sign * kernelForm W C τ u u ∧
        finrank ℝ (rightAt W C u) = 96 ∧
        Surjective (intrinsicTerminalSchur W (plane ⊓ (originalMaterialPivot (X := X) i).read.ker) C u) ∧
        Surjective (intrinsicTerminalSchur W A C u) := by
  obtain ⟨sur,all⟩ := groups
  refine ⟨sur,?_⟩
  intro τ nz sign hsign
  obtain ⟨plane,i,dim,⟨family⟩⟩ := all τ nz sign hsign
  let a : Fin (n/(17*96)) := ⟨0, Nat.div_pos large (by decide)⟩
  exact ⟨plane,i,dim,family,a,(family.mark a).onSheet.1.2,(family.mark a).signed,family.at_mark a⟩

end ElectedParameters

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
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem marks_in_chart_sources {J X Y K : Type*} (L : J → Type*)
    (U : J → Set X) (μ : J → X → K) (S : ∀ j, L j → Set (Y × X)) (V : Set Y)
    (covers : ∀ j, (⋃ i, S j i) = V ×ˢ U j)
    (rep : ∀ k : K, ∃ j, ∃ x ∈ U j, μ j x = k) (y : Y) (hy : y ∈ V) :
    ∀ k : K, ∃ j, ∃ x ∈ U j, ∃ i : L j, μ j x = k ∧ (y,x) ∈ S j i := by
  intro k
  obtain ⟨j,x,hx,eq⟩ := rep k
  have member : (y,x) ∈ ⋃ i, S j i := by
    rw [covers j]
    exact ⟨hy,hx⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp member
  exact ⟨j,x,hx,i,eq,hi⟩

private theorem original_schur_parameter_window {X Y : Type*}
    [TopologicalSpace X] [Zero X] [PseudoMetricSpace Y] [Zero Y]
    (decode : X → Y) (smooth : Continuous decode) (zero : decode 0 = 0)
    (a : ℝ) (ha : 0 < a) :
    IsOpen (decode ⁻¹' Metric.ball (0:Y) a) ∧ (0:X) ∈ decode ⁻¹' Metric.ball (0:Y) a := by
  refine ⟨Metric.isOpen_ball.preimage smooth,?_⟩
  change decode 0 ∈ Metric.ball (0:Y) a
  rw [zero]
  exact Metric.mem_ball_self ha

set_option quotPrecheck false
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'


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
local notation "wk" => SmallEndpoint.weak (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds ε δ C f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section GroupFiberProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation:max "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" basisArg:arg patchData:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

/-- A signed family for all nonzero stresses on one original material
patch, with the actual physical reading order and signs. -/
def MaterialKernelPatch.signedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      signedCubicGroups W C₀ sur τ sign (univ∩(A:Set Cov)∩{x | (originalMaterialPivot (X := Cov) j).read x=1})
        (P.cubicBeta s) (P.cubicMask s) n

/-- Keep the original sheet parameter and both Schur differentials of every group. -/
def MaterialKernelPatch.regularSignedGroupFiber (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (s : Point P) (h : (q,s.1)∈P.rawSource) : Prop :=
  let W := Forms b P s
  let C₀ := P.cubicCompression b q s (P.within_support (materialRawDecode (n := n) q,s.1) h) imm
  ∃ sur : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
    ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ sur τ sign A (Reg s) (originalMaterialPivot (X := Cov) j)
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

end GroupFiberProofs

section Elected

local notation "Directions" => (Fin 4 → RealRowCoordinates Cov)
local notation "D₄" => (n-1-96*96)
local notation "RawDim" => finrank ℝ Raw
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation "OriginalSigns" => originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε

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
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨centers,U,μ,L,count,P,charts,cover,atMark⟩ := groups
  refine ⟨centers,U,μ,L,count,P,charts,cover,?_⟩
  intro j i x hx
  exact (P j i).signed_groups_of_regular b imm q _ hx (atMark j i x hx)

/-- The chart witnesses are fixed before intersecting the two families
of conull events. Any actual selector may subsequently require this
event on its own raw parameter, using the displayed neighborhood. -/
theorem ae_original_regular_group_rotation_near (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (atlas : NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) {κ κframe : ℝ} (hκ : 0<κ)
    (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ V : Set Parameter,IsOpen V ∧ 0∈V ∧
      ∀ᵐ q : Parameter,q∈V → OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨a,ha,physical,centers,U,μ,chartSm,_,rep,charts⟩ := atlas
  choose L count P cover using charts
  letI : ∀ j,Countable (L j) := count
  let N := (j : ↥centers) × L j
  let I := N × Fin (finrank ℝ Cov)
  let pick : Fin 2 ↪ Fin 96 := Fin.castLEEmb (by decide)
  let bad := fun i : I => (P i.1.1 i.1.2).ambientFailures b (fun _ => originalMaterialPivot (X := Cov) i.2) univ imm
  obtain ⟨tail,top,_⟩ := physicalSchurThreshold_spec large
  have charts₄ (i : I) : smoothImagesIn (bad i) univ (fun k => k<RawDim+4*D₄) :=
    (P i.1.1 i.1.2).all_original_frame_charts b g ((by decide : 6400*(2048+1) ≤ 1000000000000).trans tail) imm hf hflag hsite hκ geom floor
      numeric sw K O η installed (fun _ => originalMaterialPivot (X := Cov) i.2) pick
  have four := ae_direction_outside_union (p := RawDim) (d := n-1-96*96) («G» := 4) (Y := RealRowCoordinates Cov) bad charts₄
  have high := ae_all_iff.mpr (fun i : N => (P i.1 i.2).ae_physical_high_schur_cover b g large imm geom hf hflag hsite)
  let decode := materialRawDecode (n := n)
  let V := decode ⁻¹' Metric.ball (0:Raw) a
  have win := original_schur_parameter_window decode decode.continuous (map_zero decode) a ha
  refine ⟨V,win.1,win.2,?_⟩
  · filter_upwards [four,high] with q avoid good
    intro hq
    refine ⟨centers,U,μ,L,count,P,chartSm,?_,?_⟩
    · exact marks_in_chart_sources L U (fun j x => sprayMark ord (μ j x))
        (fun j i => (P j i).source) (Metric.ball (0:Raw) a) (fun j => (cover j).1) rep (decode q) hq
    · intro j i x hx
      let p := P j i
      let s := (x,(p.rawRead (q,x)).2)
      let k := sprayMark ord (μ j x)
      have hs := p.within_support (decode q,x) hx
      have onto := (physical (decode q) hq k).2
      have reg : p.registerData b s := p.cubic_active_register b g ((by decide : 6400*(2048+1) ≤ 1000000000000).trans tail) hf hκ geom floor numeric sw K O η installed s hs
      have eligible : p.schurEligible b q s := ⟨hx,rfl,onto,reg⟩
      have hi := good ⟨j,i⟩ s eligible
      have room : n-(pencilTestDim 96 n+1)+(pencilTestDim 96 n+1)≤n := by
        exact (Nat.sub_add_cancel ((signedHighNodeThreshold96_spec top).2.trans (Nat.div_le_self n 9))).le
      refine p.original_material_regular_groups b g tail top imm geom signs q s hx rfl onto ?_ room hi
      intro T F t op ht sm fd
      obtain ⟨y,hy,allOut⟩ := avoid T F t op ht sm fd
      exact ⟨y,hy,fun l => allOut (⟨j,i⟩,l)⟩

theorem ae_original_signed_group_rotation_near (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (atlas : NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) {κ κframe : ℝ} (hκ : 0<κ)
    (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η) :
    ∃ V : Set Parameter,IsOpen V ∧ 0∈V ∧
      ∀ᵐ q : Parameter,q∈V → OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨V,op,zero,ae⟩ := ae_original_regular_group_rotation_near b «D» raw z m ρ sf θ d ds ε δ C code g
    ord radius B atlas large imm hf hflag hsite hκ geom floor signs numeric sw K O η installed
  refine ⟨V,op,zero,?_⟩
  filter_upwards [ae] with q hq
  intro hV
  exact OriginalRegularSignedGroupRotation.to_signed b «D» raw z m ρ sf θ d ds ε δ C code
    ord radius B imm q (hq hV)

local notation:max "ElectedRadii" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Prod.fst y,Subtype.val (sprayPulse lo hi ord (Prod.snd y))))
local notation:max "ElectedSphere" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (ElectedRadii radius ord) (fun _ _ => (1:ℝ)) (fun (i : Label) (y : UnitSlow) =>
    energyColumnOperator (B (Prod.fst y,Subtype.val (sprayPulse lo hi ord (Prod.snd y))) (ℓ i)))

/-- The zero member of an already elected sphere spray recovers the
rank and weak compression of its own base field at every closed mark. -/
theorem original_spray_base_rank_onto (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B) :
    (∀ y : M×Icc lo hi,allFourRankThree (B (y.1,y.2.val))) ∧
      ∀ k : PaidMark n M lo hi,Surjective (wk (B (k.1,k.2.2.val)) k) := by
  obtain ⟨normal,_,zero,_,a,ha,physical⟩ := spray
  have «near» : (0 : Raw)∈Metric.ball (0:Raw) a := by simpa using ha
  have ambient (v : UnitMark) (i : Label) :
      3≤finrank ℝ (((ElectedSphere B radius ord) 0 v.1 i).toLinearMap.range) :=
    elected_rank_of_restriction ((ElectedSphere B radius ord) 0 v.1 i) (Nrm v.1.1)
      (normal 0 v.1 i) ((physical 0 «near» v).1 i)
  constructor
  · rintro ⟨x,p⟩ i
    obtain ⟨t,rfl⟩ := sprayPulse_onto ord p
    let v : UnitMark := ((x,t),0)
    have rank := ambient v (Equiv.symm (sprayLabel n) i)
    rw [zero] at rank
    simpa only [v,Equiv.apply_symm_apply] using rank
  · intro k
    obtain ⟨v,rfl⟩ := sprayMark_onto (M := M) (n := n) ord k
    have onto := (physical 0 «near» v).2.1
    have field : (fun i => columnCoordinates ((ElectedSphere B radius ord) 0 v.1 (Equiv.symm (sprayLabel n) i)))=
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
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (retain : Parameter → Prop)
    (pick : ∀ extra : Parameter → Prop,(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter,IsOpen U →
      0∈U → ∃ q∈U,extra q ∧ retain q) (extra : Parameter → Prop) (ae : ∀ᵐ q : Parameter,extra q)
    (U : Set Parameter) (oU : IsOpen U) (zU : 0∈U) :
    ∃ q∈U,extra q ∧ retain q ∧ OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  have tail := (physicalSchurThreshold_spec large).1
  obtain ⟨rank,onto⟩ := original_spray_base_rank_onto «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
  have atlas := moving_atlas_of_elected_field «D» raw z m ρ sf θ d ds ε δ C code g ord ((by decide : 2 ≤ 1000000000000).trans tail) radius B V
    slab smooth normal rank onto posR rad href imm hf hflag hsite hinner hsol geom.1.1 hκ floor
  obtain ⟨N,hN,origin,high⟩ := ae_original_regular_group_rotation_near b «D» raw z m ρ sf θ d ds ε δ C code g
    ord radius B atlas large imm hf hflag hsite hκ geom floor signs numeric sw K O η installed
  exact elected_pick_intersection pick ae U oU zU N hN origin high

theorem elect_original_signed_groups_on_same_spray
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) (posR : ∀ i (y : M×Icc lo hi),0<radius i (y.1,y.2.val))
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (large : physicalSchurThreshold≤n) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ) (signs : OriginalSigns)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (retain : Parameter → Prop)
    (pick : ∀ extra : Parameter → Prop,(∀ᵐ q : Parameter,extra q) → ∀ U : Set Parameter,IsOpen U →
      0∈U → ∃ q∈U,extra q ∧ retain q) (extra : Parameter → Prop) (ae : ∀ᵐ q : Parameter,extra q)
    (U : Set Parameter) (oU : IsOpen U) (zU : 0∈U) :
    ∃ q∈U,extra q ∧ retain q ∧ OriginalSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q := by
  obtain ⟨q,hq,hx,keep,groups⟩ := elect_original_regular_groups_on_same_spray b «D» raw z m ρ sf θ d ds ε δ C code g
    ord radius B V slab smooth normal rad posR spray large href imm hf hflag hsite hinner hsol hκ geom floor
    signs numeric sw K O η installed retain pick extra ae U oU zU
  exact ⟨q,hq,hx,keep,OriginalRegularSignedGroupRotation.to_signed b «D» raw z m ρ sf θ d ds ε δ C code
    ord radius B imm q groups⟩


open RewrittenPrefix MaterialDirection

private local instance electedGroupFormAdd {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ

/-- At the elected rotation, each original mark has a physical chart with
the compressed complex rank bounds and a signed regular group for every
nonzero compressed stress. -/
def OriginalSignedComplexCharts (e : ℝ) (ord : lo ≤ hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) : Prop :=
  ∀ mark : Marks, ∃ (μ : ChartSpace → UnitMark) (v : ChartSpace) (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B μ),
    sprayMark ord (μ v)=mark ∧ ∃ hq : (q,v)∈P.rawSource,
      let s := (v,(P.rawRead (q,v)).2)
      let hs := P.within_support (materialRawDecode (n := n) q,v) hq
      let W := materialCubicHeld (P.cubicOperator b s)
      let C₀ := P.cubicCompression b q s hs imm
      let A := Submodule.span ℝ (Set.range (P.cubicBeta s))
      ∃ (c : «D».atlas.centers) (hx : (μ v).1.1 ∈ (extChartAt IM (c : M)).source),
        «D».atlas.bump c (μ v).1.1=1 ∧
        let basis := (materialCoframe b hx).map (P.cotangentReindex s hs).symm
        let residual := cubicComplexResidual basis W C₀
        finrank ℝ C₀.ker=n ∧
        (∀ reg : RetainedBasicRegister,
          let columns := (nativeBasicFirstMatrix (I := IM) (n := n) (M := M) (pos := pos) «D» raw (μ v).1.1
            (materialChartBasis b hx) reg).map (algebraMap ℝ ℂ)
          let basic := Submodule.span ℂ (Set.range columns.col)
          ∀ Q ∈ residual, Q ≠ 0 →
            97*n/100 ≤ Q.rank ∧ 9*finrank ℂ basic <
              10*finrank ℂ ((Matrix.toBilin (Pi.basisFun ℂ (Fin n)) Q).restrict basic).range) ∧
        (∀ a : Fin n → ℂ, a≠0 → finrank ℂ
          (complexPencilRadical residual (Submodule.span ℂ ({a} : Set _))) ≤
            n-1+13603*(Nat.sqrt n+1)) ∧
        (∀ a : Fin 2 → Fin n → ℂ, LinearIndependent ℂ a → finrank ℂ
          (complexPencilRadical residual (Submodule.span ℂ (Set.range a))) ≤
            13603*(Nat.sqrt n+1)) ∧
        ∃ sur : Surjective C₀, ∀ τ : C₀.ker, τ≠0 → ∀ sign : ℝ, sign=1 ∨ sign= -1 →
          ∃ (plane : Submodule ℝ Cov) (i : Fin (finrank ℝ Cov)), finrank ℝ plane=n/9 ∧
          ∃ family : RegularSignedGroupFamily W C₀ sur τ sign plane A (originalMaterialPivot (X := Cov) i)
            (P.cubicBeta s) (P.cubicMask s) n, ∃ j : Fin (n/(17*96)),
            let u := (family.mark j).u
            (originalMaterialPivot (X := Cov) i).read u=1 ∧ 0 < sign * kernelForm W C₀ τ u u ∧
            finrank ℝ (rightAt W C₀ u)=96 ∧
            Surjective (intrinsicTerminalSchur W (plane⊓(originalMaterialPivot (X := Cov) i).read.ker) C₀ u) ∧
            Surjective (intrinsicTerminalSchur W A C₀ u)

/-- Read the complex and signed pencil data on an already elected physical
rotation. The basis and full signed family come from that rotation's atlas. -/
theorem OriginalRegularSignedGroupRotation.complex_charts_at_rotation
    (ord : lo ≤ hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (large : 17*96 ≤ n) {κ : ℝ} (geom : Runtime κ)
    (directions : ∀ mark : Marks, NativeStress.OriginalComplexDirections (I := IM) (n := n) (M := M) (pos := pos) «D» b mark.1
      (NativeStress.nativeOriginalHeldOperator (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ θ d ds δ C code ε mark))
    (groups : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code
      ord radius B imm q) :
    OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code ε ord radius B imm q := by
  obtain ⟨centers,U,μ,L,count,chart,_,represented,groupAt⟩ := groups
  intro mark
  obtain ⟨j,v,_,l,hmark,src⟩ := represented mark
  let P := chart j l
  let k := sprayMark ord (μ j v)
  refine ⟨μ j,v,P,hmark,src,?_⟩
  intro s hs W C₀ A
  have onto := P.compression_onto_on_rawSource b g imm geom q s src
  have dim : finrank ℝ C₀.ker=n :=
    (P.original_direction_geometry b g ((by decide : 2 ≤ 17*96).trans large) imm geom q s src onto).2.2.1
  obtain ⟨c,hx,hp,same,subspace,bounds⟩ := P.complex_direction_geometry b imm q s src (directions k)
  obtain ⟨one,two⟩ := bounds _ subspace
  have inOriginal := subspace.trans same.le
  refine ⟨c,hx,hp,dim,?_,one,two,?_⟩
  · intro reg cols basicSpace Q hQ nz
    exact ((geom.2.2 k).2.2.2.1 c hx reg) Q (inOriginal hQ) nz
  exact elected_regular_marks W C₀ A (P.cubicBeta s) (P.cubicMask s) large (groupAt j l v src)

/-- Choose the physical coupling and then the single rotation satisfying both
the four-direction and high-Schur incidence tests. Every compression at every
original mark has an actual selected direction on each signed sheet for every
nonzero compressed stress. The full and basic complex ranks and the radical
fees are read in this same compression chart. -/
theorem elect_original_signed_regular_directions
    (hn : max nativeComplexDirectionThreshold physicalSchurThreshold ≤ n)
    (ord : lo ≤ hi) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (full : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (upper : ℝ) (hu : 0 < upper) :
    100*(13603*(Nat.sqrt n+1)) < n ∧
    ∃ e ∈ Ioo 0 upper, ∃ (κ : ℝ) (E : Endp e), 0 < κ ∧
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code e κ ∧
      ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds e) ∧
      (∀ k : Marks,Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k)) ∧
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0 < radius i (y.1,y.2.val)) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr), IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          (∀ (y : Slo) k, 2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
            (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C e y.1 y.2 E.fourier
              (fun i => radius i (y.1,y.2.val))))) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds e δ C code (f := f) ord radius B ∧
          ∀ (extra : Parameter → Prop), (∀ᵐ q : Parameter, extra q) →
            ∀ R : Set Parameter, IsOpen R → 0∈R → ∃ q∈R, extra q ∧
              OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q ∧
              OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds e δ C code ord radius B imm q ∧
              OriginalSignedComplexCharts b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q := by
  have hc04 : nativeComplexDirectionThreshold ≤ n := (le_max_left _ _).trans hn
  have hSchur : physicalSchurThreshold ≤ n := (le_max_right _ _).trans hn
  have tail := (physicalSchurThreshold_spec hSchur).1
  have basic := NativeMainlineWindow.basic (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code full
  have exactHeld := NativeBasicRankWindow.exact_held (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨t₀,κ₀,ht₀,hκ₀,optional⟩ :=
    NativeExactHeldWindow.original_optional_floor (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z sf ds b m ρ θ d g lo hi δ C code exactHeld
  obtain ⟨t₁,_,ht₁,_,signed⟩ :=
    original_material_signature_window b «D» raw z m ρ sf θ d ds δ C code g full
  obtain ⟨_,_,pay⟩ := full
  obtain ⟨_,_,t₂,_,ht₂,_,_,_,_,_,solve,works⟩ := pay
  let limit := min upper (min t₀ (min t₁ t₂))
  have hlim : 0 < limit := lt_min hu (lt_min ht₀ (lt_min ht₁ ht₂))
  obtain ⟨slack,e,he,κ,E,hκ,geom,fields⟩ :=
    elect_original_regular_cubic_sheets («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (δ:=δ) (C:=C) (code:=code) (b := b) (g := g) (seed := seed) hc04 ord href imm hf
      hflag hsite hinner full numeric sw K O η installed limit hlim
  obtain ⟨inside,h₀,h₁,habs,h₂⟩ := elected_common_bounds (u := upper) (a := t₀) (b := t₁) (c := t₂) he
  have floor := optional e h₀
  have solSmooth := (solve e habs).1
  have signs := (signed e h₁).2
  have paid := works e h₂
  have heldOnto (k : Marks) : Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C e k) :=
    ((paid.1.1.1.2.2.2 k).1).1
  refine ⟨slack,e,inside,κ,E,hκ,geom,solSmooth,heldOnto,?_⟩
  intro radius rad hr
  obtain ⟨V,B,op,slab,sm,norm,compare,spray,draw⟩ := fields radius rad hr
  refine ⟨V,B,op,slab,sm,norm,compare,spray,?_⟩
  intro extra good R hR zero
  let keep := fun q : Parameter => OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code e ord radius B imm q
  have selector : ∀ test : Parameter → Prop, (∀ᵐ q : Parameter, test q) →
      ∀ S : Set Parameter, IsOpen S → 0∈S → ∃ q∈S, test q ∧ keep q := by
    intro test ht S hopen base
    exact elected_retain_rotation (draw test ht S hopen base)
  obtain ⟨q,hq,pass,rotation,groups⟩ := elect_original_regular_groups_on_same_spray
    b «D» raw z m ρ sf θ d ds e δ C code g ord radius B V slab sm norm rad hr spray hSchur
    href imm hf hflag hsite hinner solSmooth hκ₀ geom floor signs numeric sw K O η installed
    keep selector extra good R hR zero
  refine ⟨q,hq,pass,rotation,groups,?_⟩
  refine OriginalRegularSignedGroupRotation.complex_charts_at_rotation b «D» raw z m ρ sf θ d ds
    e δ C code g ord radius B imm q ((by decide : 17*96 ≤ 1000000000000).trans tail) geom ?_ groups
  intro k
  exact NativeStress.original_complex_direction_bounds «D» b _ _
    (NativeStress.native_original_products «D» raw hf z m ρ θ d ds δ C code e k) (paid.1.1.2 k)

end Elected

#print axioms original_spray_base_rank_onto
#print axioms elect_original_signed_groups_on_same_spray
#print axioms elect_original_regular_groups_on_same_spray

#print axioms ae_original_signed_group_rotation_near
#print axioms MaterialKernelPatch.signed_groups_of_regular
#print axioms OriginalRegularSignedGroupRotation.to_signed
#print axioms ae_original_regular_group_rotation_near
#print axioms OriginalRegularSignedGroupRotation.complex_charts_at_rotation
#print axioms elect_original_signed_regular_directions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
