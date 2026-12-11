import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-! Finite-order prices for the actual Gaussian products and structured target on the same moving signed-group cores. Arbitrary appointed tangent and normal frames are not assumed smooth. -/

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
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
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


section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)




open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))
local notation:max "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)


variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => Zmark (AtCompression q a ha imm)
local notation:max "Pair" w:arg hx:arg j:arg => P.movingGaussianMatrices b q a ha imm names basis coords (w).1.1 (w).1.2 hx
  (prog.u j w) (prog.right j w) (prog.left j w)


variable {b P}
local notation "Entry" => Gamma × Fin 2 × Fin 2 × Fin 96 × Fin 96

/-- The actual invariant product, retaining the two fast columns, both group
slots, and both original left-kernel labels. -/
def MaterialKernelPatch.RawSignedProgram.gaussianProduct (i : Entry) (w : Z) : ℝ :=
  if hx : w.1∈P.rawSource then
    (((Pair w hx i.1).1 i.2.1).transpose * (Pair w hx i.1).2 i.2.2.1) i.2.2.2.1 i.2.2.2.2
  else 0

theorem MaterialKernelPatch.RawSignedProgram.gaussianProduct_smooth
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (i : Entry) : ContDiffOn ℝ ∞ (prog.gaussianProduct names basis coords i) prog.region :=
  prog.product_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto
    i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2

/-- These prices concern actual full derivatives in raw parameter, marked
material coordinates, and original stress coordinates. -/
def MaterialKernelPatch.RawSignedProgram.gaussianJetBounds (order : ℕ) (K : Set Z) (price : ℝ) : Prop :=
  (∀ i k,k≤order → ∀ w∈K,
    ‖iteratedFDeriv ℝ k (prog.gaussianProduct names basis coords i) w‖≤price) ∧
  (∀ k,k≤order → ∀ w∈K,
    ‖iteratedFDeriv ℝ k
      (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left) w‖≤price)

theorem MaterialKernelPatch.RawSignedProgram.gaussianJetBounds.mono
    {order : ℕ} {K : Set Z} {price price' : ℝ} (large : price≤price')
    (paid : prog.gaussianJetBounds names basis coords order K price) :
    prog.gaussianJetBounds names basis coords order K price' :=
  ⟨fun i k hk w hw => (paid.1 i k hk w hw).trans large,
   fun k hk w hw => (paid.2 k hk w hw).trans large⟩

theorem MaterialKernelPatch.RawSignedProgram.gaussianJetBounds.restrict
    {order order' : ℕ} {K K' : Set Z} {price : ℝ} (lower : order'≤order) (within : K'⊆K)
    (paid : prog.gaussianJetBounds names basis coords order K price) :
    prog.gaussianJetBounds names basis coords order' K' price :=
  ⟨fun i k hk w hw => paid.1 i k (hk.trans lower) w (within hw),
   fun k hk w hw => paid.2 k (hk.trans lower) w (within hw)⟩

/-- A single constant bounds every entry and the complete structured target
through the nominated order on the same compact core. The program supplies
joint smoothness; no regularity of the appointed frames is an extra input. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_jets
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ price : ℝ,0<price ∧ prog.gaussianJetBounds names basis coords order K price := by
  obtain ⟨p,pp,hp⟩ := Continuation.compactChartFiniteOrders order
    (prog.gaussianProduct names basis coords) (fun _ => K) (fun _ => prog.region)
    (fun _ => compact) (fun _ => prog.opened) (fun _ => within)
    (fun i => (prog.gaussianProduct_smooth names basis coords width spray hf hflag hsite hinner hsol gonto i).of_le (by simp))
  obtain ⟨t,tp,ht⟩ := Continuation.compactChartFiniteOrders (I := Unit) order
    (fun _ => P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left)
    (fun _ => K) (fun _ => prog.region) (fun _ => compact) (fun _ => prog.opened) (fun _ => within)
    (fun _ => (prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto).of_le (by simp))
  refine ⟨max p t,pp.trans_le (le_max_left _ _),?_,?_⟩
  · exact fun i k hk w hw => (hp i k hk w hw).trans (le_max_left _ _)
  · exact fun k hk w hw => (ht () k hk w hw).trans (le_max_right _ _)

/-- The lower bounds and derivative prices are obtained from one program on
one core. Their witnesses are retained together for later finite covers. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_prices_and_floors
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ w∈K,∃ hx : w.1∈P.rawSource,prog.floorAt w hx κ) ∧
      prog.gaussianJetBounds names basis coords order K price := by
  obtain ⟨κ,hκ,low⟩ := prog.compact_floors width spray hf hflag hsite K compact within
  obtain ⟨price,pos,high⟩ := prog.compact_gaussian_jets names basis coords width spray hf hflag hsite hinner
    hsol gonto order K compact within
  exact ⟨κ,price,hκ,pos,low,high⟩

/-- Reparameterizing a real program before pricing gives bounds for the
actual pullbacks. This applies to the chart and pulse changes in a later
installation without replacing the Gaussian product by a chosen frame. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_jets
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (order : ℕ) (ψ : X→Z) (K V : Set X) (compact : IsCompact K) (opened : IsOpen V) (within : K⊆V)
    (smooth : ContDiffOn ℝ ∞ ψ V) (maps : MapsTo ψ V prog.region) :
    ∃ price : ℝ,0<price ∧
      (∀ i k,k≤order → ∀ x∈K,
        ‖iteratedFDeriv ℝ k (prog.gaussianProduct names basis coords i ∘ ψ) x‖≤price) ∧
      (∀ k,k≤order → ∀ x∈K,‖iteratedFDeriv ℝ k
        (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left ∘ ψ) x‖≤price) := by
  obtain ⟨p,pp,hp⟩ := Continuation.compactChartPullbackFiniteOrders order
    (prog.gaussianProduct names basis coords) (fun _ => ψ) (fun _ => K) (fun _ => V) (fun _ => prog.region)
    (fun _ => compact) (fun _ => opened) (fun _ => within) (fun _ => smooth.of_le (by simp))
    (fun _ => maps)
    (fun i => (prog.gaussianProduct_smooth names basis coords width spray hf hflag hsite hinner hsol gonto i).of_le (by simp))
  obtain ⟨t,tp,ht⟩ := Continuation.compactChartPullbackFiniteOrders (I := Unit) order
    (fun _ => P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left)
    (fun _ => ψ) (fun _ => K) (fun _ => V) (fun _ => prog.region)
    (fun _ => compact) (fun _ => opened) (fun _ => within) (fun _ => smooth.of_le (by simp)) (fun _ => maps)
    (fun _ => (prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto).of_le (by simp))
  refine ⟨max p t,pp.trans_le (le_max_left _ _),?_,?_⟩
  · exact fun i k hk x hx => (hp i k hk x hx).trans (le_max_left _ _)
  · exact fun k hk x hx => (ht () k hk x hx).trans (le_max_right _ _)

local notation "Spatial" => ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker

/-- Fixed-parameter derivatives are genuine derivatives in the marked
material and stress variables. Joint smoothness is used to obtain one
constant for every parameter in the original compact parameter family. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_jets
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter) (K : Set Spatial) (compactA : IsCompact A) (compactK : IsCompact K)
    (within : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ price : ℝ,0<price ∧
      (∀ i k,k≤order → ∀ p∈A,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun y : Spatial => prog.gaussianProduct names basis coords i ((p,y.1),y.2)) x‖≤price) ∧
      (∀ k,k≤order → ∀ p∈A,∀ x∈K,‖iteratedFDeriv ℝ k
        (fun y : Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
          prog.u prog.right prog.left ((p,y.1),y.2)) x‖≤price) := by
  let repack (v : Parameter×Spatial) : Z := ((v.1,v.2.1),v.2.2)
  let U : Set (Parameter×Spatial) := repack ⁻¹' prog.region
  have sr : ContDiff ℝ ∞ repack := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have opened : IsOpen U := prog.opened.preimage sr.continuous
  have contained : A×ˢK⊆U := fun v hv => within v.1 hv.1 v.2 hv.2
  have entrySmooth (i : Entry) : ContDiffOn ℝ order
      (fun v : Parameter×Spatial => prog.gaussianProduct names basis coords i (repack v)) U :=
    ((prog.gaussianProduct_smooth names basis coords width spray hf hflag hsite hinner hsol gonto i).comp
      sr.contDiffOn (fun _ h => h)).of_le (by simp)
  have targetSmooth : ContDiffOn ℝ order
      (fun v : Parameter×Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
        prog.u prog.right prog.left (repack v)) U :=
    ((prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto).comp
      sr.contDiffOn (fun _ h => h)).of_le (by simp)
  obtain ⟨p,pp,hp⟩ := Continuation.compactSmoothParameterFiniteOrdersOn order
    (fun i (v : Parameter×Spatial) => prog.gaussianProduct names basis coords i (repack v))
    (fun _ => U) (fun _ => opened) entrySmooth A K compactA compactK (fun _ => contained)
  obtain ⟨t,tp,ht⟩ := Continuation.compactSmoothParameterFiniteOrdersOn (I := Unit) order
    (fun _ (v : Parameter×Spatial) => P.continuedGaussianTarget b q a ha imm names basis coords
      prog.u prog.right prog.left (repack v))
    (fun _ => U) (fun _ => opened) (fun _ => targetSmooth) A K compactA compactK (fun _ => contained)
  refine ⟨max p t,pp.trans_le (le_max_left _ _),?_,?_⟩
  · exact fun i k hk p hpA x hx => (hp i k hk p hpA x hx).trans (le_max_left _ _)
  · exact fun k hk p hpA x hx => (ht () k hk p hpA x hx).trans (le_max_right _ _)

/-- The original signed and span floors survive a genuine chart pullback,
with the derivative price for that very pullback, on its full compact core. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_prices_and_floors
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (order : ℕ) (ψ : X→Z) (K V : Set X) (compact : IsCompact K) (opened : IsOpen V) (within : K⊆V)
    (smooth : ContDiffOn ℝ ∞ ψ V) (maps : MapsTo ψ V prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ x∈K,∃ hx : (ψ x).1∈P.rawSource,prog.floorAt (ψ x) hx κ) ∧
      (∀ i k,k≤order → ∀ x∈K,
        ‖iteratedFDeriv ℝ k (prog.gaussianProduct names basis coords i ∘ ψ) x‖≤price) ∧
      (∀ k,k≤order → ∀ x∈K,‖iteratedFDeriv ℝ k
        (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left ∘ ψ) x‖≤price) := by
  have compactImage : IsCompact (ψ '' K) := compact.image_of_continuousOn (smooth.continuousOn.mono within)
  have imageWithin : ψ '' K⊆prog.region := by
    rintro _ ⟨x,hx,rfl⟩
    exact maps (within hx)
  obtain ⟨κ,hκ,low⟩ := prog.compact_floors width spray hf hflag hsite (ψ '' K) compactImage imageWithin
  obtain ⟨price,hp,entries,target⟩ := prog.compact_gaussian_pullback_jets names basis coords width spray hf hflag
    hsite hinner hsol gonto order ψ K V compact opened within smooth maps
  exact ⟨κ,price,hκ,hp,fun x hx => low (ψ x) ⟨x,hx,rfl⟩,entries,target⟩

/-- The fixed-parameter derivative prices and all four floors hold together
for the original compact raw family and marked core, with the same program. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_prices_and_floors
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter) (K : Set Spatial) (compactA : IsCompact A) (compactK : IsCompact K)
    (within : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧
      (∀ p∈A,∀ x∈K,∃ hx : (p,x.1)∈P.rawSource,prog.floorAt ((p,x.1),x.2) hx κ) ∧
      (∀ i k,k≤order → ∀ p∈A,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun y : Spatial => prog.gaussianProduct names basis coords i ((p,y.1),y.2)) x‖≤price) ∧
      (∀ k,k≤order → ∀ p∈A,∀ x∈K,‖iteratedFDeriv ℝ k
        (fun y : Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
          prog.u prog.right prog.left ((p,y.1),y.2)) x‖≤price) := by
  let repack (v : Parameter×Spatial) : Z := ((v.1,v.2.1),v.2.2)
  have smooth : ContDiff ℝ ∞ repack := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have compact : IsCompact (repack '' (A×ˢK)) := (compactA.prod compactK).image smooth.continuous
  have contained : repack '' (A×ˢK)⊆prog.region := by
    rintro _ ⟨v,hv,rfl⟩
    exact within v.1 hv.1 v.2 hv.2
  obtain ⟨κ,hκ,low⟩ := prog.compact_floors width spray hf hflag hsite (repack '' (A×ˢK)) compact contained
  obtain ⟨price,hp,entries,target⟩ := prog.compact_gaussian_fixed_parameter_jets names basis coords width spray hf
    hflag hsite hinner hsol gonto order A K compactA compactK within
  exact ⟨κ,price,hκ,hp,fun p hpA x hx => low ((p,x.1),x.2) ⟨(p,x),⟨hpA,hx⟩,rfl⟩,entries,target⟩

/-- The complete physical price book keeps the prescribed-metric stress
norm, the original normal-dual norm, all four numerical floors, and the
full Gaussian derivative bounds on exactly the same continued program. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧ prog.gaussianJetBounds names basis coords order K price ∧
      ∀ w∈K,∃ hx : w.1∈P.rawSource,
        let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
        let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
        let frame := fun i : Gamma×Fin 96 =>
          (nat (e ((cubicKernelCoordinatesEquiv _).symm (prog.left i.1 w i.2)))).val
        let hs := P.within_support (materialRawDecode w.1.1,w.1.2) hx
        let k := sprayMark ord (μ w.1.2)
        let s := MarkAt w.1.1 w.1.2
        let W := Forms b P s
        let C' := AtCompression w.1.1 w.1.2 hx imm
        prog.floorAt w hx κ ∧
          (∀ t : Gamma×Fin 96 → ℝ,‖t‖=1 →
            κ≤stressMetricForm g k.1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
          ∃ (onto' : Surjective C') (right : ∀ j i,prog.right j w i∈rightAt W C' (prog.u j w)),
            let weak := fun i : Gamma×Fin 2 => P.physicalWeakReading b w.1.1 s hs imm onto'
              (prog.u i.1 w) ⟨_,right i.1 i.2⟩
            ∀ t : Gamma×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖ := by
  obtain ⟨κ,hκ,low⟩ := prog.compact_original_group_norms g width spray hf hflag hsite hinner hsol K compact within
  obtain ⟨price,hp,high⟩ := prog.compact_gaussian_jets names basis coords width spray hf hflag hsite hinner
    hsol gonto order K compact within
  exact ⟨κ,price,hκ,hp,high,low⟩

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_prices_and_floors
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_prices_and_floors
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_prices_and_floors

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
