import CriticalEmbedding.Coefficients.NativeBufferedGaussianData
import CriticalEmbedding.Coefficients.NativeGaussianUnitElection
import CriticalEmbedding.Coefficients.NativeSignedSchurElection
import CriticalEmbedding.Coefficients.NativeGaussianRoomCover

/-! Choose the first regular center and one persistent rotation for the original
physical readings, both signs and all orders of finite Gaussian room estimates. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
open MeasureTheory
open scoped MeasureTheory
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode (n := n) q) y i
local notation "Hold₄" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lowerₚ) (hi := upperₚ) (code := code) «D» raw z m ρ θ d ds δ C ε

open _root_.CriticalEmbedding.Endpoint CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)

variable (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation:max "Regular" B:arg q:arg imm:arg =>
  OriginalRegularSignedGroupRotation (lo := lowerₚ) (hi := upperₚ) (f := f)
    b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q
local notation:max "Rotation" B:arg q:arg imm:arg =>
  OriginalFourRotation (lo := lowerₚ) (hi := upperₚ) (f := f)
    b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q
local notation:max "Units" B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f := f) (lo := lowerₚ) (hi := upperₚ) g radius₁ B
local notation:max "Reads" spray:arg q:arg => OriginalGaussianReads («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf)
  (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (χ := χ)
  (weight := weight) (weak := weak) (fields := fields) spray q
local notation:max "Stable" B:arg imm:arg q:arg sign:arg y:arg =>
  OriginalGaussianNeighborhoodAt (lo := lowerₚ) (hi := upperₚ) (f := f)
    b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q sign y

/-- Keep the original readings at the selected rotation while choosing a common
room budget for both signs at each requested derivative order. -/
theorem RotatedRegularOriginalMean.buffered_gaussian_program
    (hn : 16320≤n) (imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) (sw : Fin 2 → M → ℝ)
    (cores supports : Site → Set M) (margin : ℝ)
    (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw cores supports d ds margin)
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (rotations : RotatedRegularOriginalMean b «D» raw z m ρ sf θ d ds ε δ C code seed χ weight weak fields imm) :
    BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm := by
  obtain ⟨E,V,B,opened,slab,smooth,norm,compare,spray,pick⟩ := rotations
  refine ⟨E,V,B,opened,slab,smooth,norm,compare,spray,?_⟩
  intro extra ae U openU origin
  let keep (p : Parameter) := Regular B p imm ∧ Rotation B p imm ∧
    (∀ (y : PhysicalSlow) (i : Label),seedColumnEnergy (accel B p y i)=1) ∧ Reads spray p
  obtain ⟨R,openR,zeroR,every⟩ :=
    materialPairRegular_near «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B spray
  have first (test : Parameter → Prop) (ht : ∀ᵐ p : Parameter,test p) :
      ∃ p∈U∩R,test p ∧ keep p := pick test ht (U∩R) (openU.inter openR) ⟨origin,zeroR⟩
  obtain ⟨q,hq,_,kept,persist⟩ := elect_persistent_material_point volume first ae
  have gonto (k : PaidMark n M lowerₚ upperₚ) : Surjective (Hold₄ k) := by
    have held : ExactHeldMap n (Hold₄ k).toLinearMap := (geom.choose_spec.2.2.1 k).1.1
    exact held.1
  obtain ⟨r,hr,simultaneous⟩ := OriginalRegularSignedGroupRotation.ae_gaussian_neighborhood_both b «D» raw z m
    ρ sf θ d ds ε δ C code g hn (materialPulseInterval 4).2.1 radius₁ B spray imm q (every q hq.2)
      hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto kept.1
  let passed (p : Parameter) := ∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 → Stable B imm q sign y
  have late : ∀ᵐ p : Parameter,p∈Metric.ball q r → passed p :=
    simultaneous.mono fun _ yes hp => yes (Metric.ball_subset_closedBall hp)
  obtain ⟨p,_,saved,gauss⟩ := PersistentMaterialPoint.choose_inside volume persist (Metric.ball q r)
    Metric.isOpen_ball (Metric.mem_ball_self hr) passed late
  obtain ⟨hp,test,groups,rotation,unit,reads⟩ := saved
  have point : ∀ y∈Units B,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B imm q sign y :=
    fun y hy atP sign hs => OriginalGaussianNeighborhoodAt.to_point b (gauss y hy atP sign hs)
  refine ⟨q,hq.1,p,hp.1,test,groups,rotation,unit,reads,every p hp.2,gauss,?_,?_⟩
  · exact gaussian_directions_of_unit_election (ord := orderₚ) (radius := radius₁)
      (B := B) (imm := imm) (q := q) b g p point
  · intro order
    exact finite_gaussian_rooms_both_signs b «D» raw z m ρ sf θ d ds ε δ C code g (materialPulseInterval 4).2.1
      radius₁ B spray imm q p hf hflag sites.layout.selector_smooth sites.layout.donor_smooth solved.2.1 gonto
      groups order gauss

#print axioms RotatedRegularOriginalMean.buffered_gaussian_program

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
